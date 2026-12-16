import Elegant.Layered.FamilyAssembly
import Elegant.Kinds.Flowchart
import Elegant.Layered.LayeredAdmission
import Elegant.Layered.InputFixedFit
import Elegant.Layered.BoxRouteIdsDisjoint
import ElegantGeometry.Validator

set_option autoImplicit false
/-! Both flowchart candidates must come from an admitted family execution. Restoring the authored direction transports hard constraints through route reversal. -/

namespace Elegant
namespace Kinds

/-- The adapter's scene has the family's dump; the guard and the family run behind a
successful layout. -/
private theorem flowchart_family_spec {m : Model} {r : Layered.FamilyResult}
    (h : Flowchart.family m = .ok r) :
    ∃ res, Layered.layeredAdmissibleB (Flowchart.input m) = true ∧
      Layered.layoutFamily (Flowchart.input m) m.options = .ok res ∧
      r.scene.layoutDump = res.scene.layoutDump := by
  unfold Flowchart.family at h
  cases ha : Layered.admit (Flowchart.input m)
      (Layered.layoutFamily (Flowchart.input m) m.options) with
  | error e => simp [ha, bind, Except.bind] at h
  | ok fam =>
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨hadm, hfam⟩ := Layered.admit_ok ha
    subst h
    exact ⟨fam, hadm, hfam,
      (Flowchart.placeIcons_layoutDump _ _).trans
        (Scene.projectCellAttachments_layoutDump _ _)⟩

private theorem flowchart_family_valid {m : Model} {r : Layered.FamilyResult}
    (h : Flowchart.family m = .ok r) : HardConstraints r.scene.layoutDump := by
  obtain ⟨res, hadm, hf, hd⟩ := flowchart_family_spec h
  rw [hd]
  obtain ⟨hids, hdisj, _, _⟩ := Layered.layeredAdmissibleB_spec hadm m.options
  exact Layered.PipelineImpl.layoutFamily_valid_of_seams hids
    (Layered.PipelineImpl.inputFixedFit_of_nil (inp := Flowchart.input m) rfl)
    hdisj hf

theorem flowchart_layout_spec {m : Model} {r : Layered.FamilyResult}
    (h : Flowchart.layout m = .ok r) :
    ∃ base res, Flowchart.family m = .ok base ∧
      Layered.layeredAdmissibleB (Flowchart.input m) = true ∧
      Layered.layoutFamily (Flowchart.input m) m.options = .ok res ∧
      base.scene.layoutDump = res.scene.layoutDump ∧ r = Flowchart.choose m base := by
  unfold Flowchart.layout at h
  cases he : Flowchart.family m with
  | error e => rw [he] at h; cases h
  | ok base =>
    rw [he] at h
    obtain ⟨res, hadm, hf, hd⟩ := flowchart_family_spec he
    exact ⟨base, res, rfl, hadm, hf, hd, (Except.ok.inj h).symm⟩

theorem flowchart_valid_of_seams
    {m : Model} {r : Layered.FamilyResult}
    (h : Flowchart.layout m = .ok r) :
    HardConstraints r.scene.layoutDump := by
  obtain ⟨base, _, hb, _, _, _, rfl⟩ := flowchart_layout_spec h
  have hbase := flowchart_family_valid hb
  unfold Flowchart.choose
  split
  · exact hbase
  · dsimp only
    split
    · exact hbase
    · split
      · exact hbase
      · split
        · exact hbase
        · rename_i alternative ha
          dsimp only
          split
          · exact Layered.orientFeedbackRoute_valid (Flowchart.feedbackIds m).contains
              (flowchart_family_valid ha)
          · exact hbase
end Kinds
end Elegant
