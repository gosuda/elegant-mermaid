use super::*;
use crate::termgfx::Mode;

#[test]
fn replay_revisions_continue_past_model_bound() {
    let mut viewer = Viewer {
        state: ViewState::new("diagram.mmd", 80, 24, Mode::Cells),
        options: Options::new("elegant-light"),
        colour: false,
        depth: mermaid::cells::ColorMode::Ansi16,
        source: b"flowchart LR\nA --> B\n".to_vec(),
        image: None,
        scheduler: SchedulerState::initial(),
    };
    for _ in 0..12 {
        viewer.edited();
    }
    assert_eq!(viewer.scheduler.latest, 12);
    assert!(
        viewer.settle().is_ok(),
        "replay_revisions_continue_past_model_bound: expected {} to hold (observed false)",
        stringify!(viewer.settle().is_ok())
    );
    assert_eq!(viewer.state.displayed, 12);
    assert_eq!(viewer.state.frame_rev, 12);
    assert_eq!(viewer.scheduler.inflight, 0);
}

#[test]
fn stale_error_preserves_good_content() {
    let mut viewer = Viewer {
        state: ViewState::new("diagram.mmd", 80, 24, Mode::Cells),
        options: Options::new("elegant-light"),
        colour: false,
        depth: mermaid::cells::ColorMode::Ansi16,
        source: b"flowchart LR\nA[alpha] --> B\n".to_vec(),
        image: None,
        scheduler: SchedulerState::initial(),
    };
    viewer.edited();
    assert!(
        viewer.settle().is_ok(),
        "stale_error_preserves_good_content: expected {} to hold (observed false)",
        stringify!(viewer.settle().is_ok())
    );
    let good = viewer.state.text.clone();
    viewer.source = b"unknown-kind\n".to_vec();
    viewer.edited();
    assert!(
        viewer.settle().is_ok(),
        "stale_error_preserves_good_content: expected {} to hold (observed false)",
        stringify!(viewer.settle().is_ok())
    );
    assert_eq!(viewer.state.text, good);
    assert_eq!(viewer.state.frame_rev, 1);
    assert_eq!(viewer.state.displayed, 2);
    assert_eq!(viewer.state.panel, Panel::Diagnostics);
}

#[test]
fn clipped_cell_rows_change_ink_only_for_visible_non_spaces() {
    let row = "\x1b[31m│  \x1b[39mA B  \x1b[31m│\x1b[39m";
    assert_eq!(colored_slice(row, 1, 7), "  A B  ");
    assert_eq!(colored_slice(row, 1, 10), "  A B  \x1b[31m│  \x1b[39m");
    assert_eq!(colored_slice(row, 0, 2), "\x1b[31m│ \x1b[39m");
    assert_eq!(colored_slice(row, 0, 6), "\x1b[31m│  \x1b[39mA B");
    assert_eq!(colored_slice("a\x07b", 0, 5), "a\u{fffd}b  ");
}

#[test]
fn worker_exiting_without_reply_yields_worker_failed() {
    fn silent_exit_spawner(
        _job: WorkerJob,
        sender: mpsc::SyncSender<RenderCompletion>,
    ) -> std::thread::JoinHandle<()> {
        std::thread::spawn(move || {
            drop(sender);
        })
    }

    let mut viewer = Viewer {
        state: ViewState::new("diagram.mmd", 80, 24, Mode::Cells),
        options: Options::new("elegant-light"),
        colour: false,
        depth: mermaid::cells::ColorMode::Ansi16,
        source: b"flowchart LR\nA --> B\n".to_vec(),
        image: None,
        scheduler: SchedulerState::initial(),
    };
    viewer.edited();
    let mut session = LiveSession::with_spawner(silent_exit_spawner);
    let deadline = Instant::now() + Duration::from_secs(2);
    let mut failed = false;
    while Instant::now() < deadline {
        match session.service_render(&mut viewer) {
            Ok(()) => std::thread::sleep(Duration::from_millis(5)),
            Err(ViewError::WorkerFailed) => {
                failed = true;
                break;
            }
            Err(other) => unreachable!("unexpected error: {other}"),
        }
    }
    assert!(failed, "expected WorkerFailed within bounded wait");
}

#[test]
fn live_session_handles_rapid_edits_cancellation_and_normal_drop() -> Result<(), ViewError> {
    let mut viewer = Viewer {
        state: ViewState::new("diagram.mmd", 80, 24, Mode::Cells),
        options: Options::new("elegant-light"),
        colour: false,
        depth: mermaid::cells::ColorMode::Ansi16,
        source: b"flowchart LR\nA[first] --> B\n".to_vec(),
        image: None,
        scheduler: SchedulerState::initial(),
    };
    let mut session = LiveSession::new();
    viewer.edited();
    session.service_render(&mut viewer)?;
    // Rapid edits while revision 1 is in flight cancel revision 1 and converge to revision 3.
    viewer.install_source(b"flowchart LR\nA[second] --> B\n".to_vec());
    viewer.edited();
    viewer.install_source(b"flowchart LR\nA[third] --> B\n".to_vec());
    viewer.edited();

    let deadline = Instant::now() + Duration::from_secs(5);
    while viewer.state.displayed < 3 && Instant::now() < deadline {
        session.service_render(&mut viewer)?;
        std::thread::sleep(Duration::from_millis(5));
    }
    assert_eq!(viewer.state.displayed, 3);
    assert!(
        viewer.state.text.iter().any(|line| line.contains("third")),
        "expected latest revision text: {:?}",
        viewer.state.text
    );
    drop(session);
    Ok(())
}

#[test]
fn older_worker_reply_cannot_reset_current_block_selection() {
    let mut state = ViewState::new("doc.md", 80, 24, Mode::Cells);
    let mut current = RevisionResult::new(2);
    current.kind = Some("flowchart".into());
    current.block = Some((2, 2));
    state.display(&current);
    assert_eq!(state.block, Some((2, 2)));

    let mut stale_reply = RevisionResult::new(1);
    stale_reply.kind = Some("flowchart".into());
    stale_reply.block = Some((1, 2));
    state.display(&stale_reply);
    assert_eq!(state.displayed, 2);
    assert_eq!(state.block, Some((2, 2)));
}
