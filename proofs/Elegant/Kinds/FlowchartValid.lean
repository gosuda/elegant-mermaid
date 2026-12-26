import Elegant.Layered.FamilyAssembly
import Elegant.Kinds.Flowchart
import Elegant.Layered.LayeredAdmission
import Elegant.Layered.InputFixedFit
import Elegant.Layered.BoxRouteIdsDisjoint
import ElegantGeometry.Validator

set_option autoImplicit false
/-! Both flowchart candidates must come from an admitted family execution, and any reciprocal-hub
port refinement is gated by the executable hard-constraint validator. Restoring the authored
direction transports hard constraints through route reversal. -/

namespace Elegant
namespace Kinds

/-- The adapter's scene has the family's dump; size computation, the guard, the family,
and outline/icon decoration run behind a successful layout. -/
private theorem flowchart_family_spec {m : Model} {r : Layered.FamilyResult}
    (h : Flowchart.family m = .ok r) :
    ∃ fixed res, Flowchart.sizes m = .ok fixed ∧
      Layered.layeredAdmissibleB (Flowchart.input m fixed) = true ∧
      Layered.layoutFamily (Flowchart.input m fixed) m.options = .ok res ∧
      r.scene.layoutDump = res.scene.layoutDump := by
  unfold Flowchart.family at h
  cases hs : Flowchart.sizes m with
  | error e => simp [hs] at h
  | ok fixed =>
    cases ha : Layered.admit (Flowchart.input m fixed)
        (Layered.layoutFamily (Flowchart.input m fixed) m.options) with
    | error e => simp [hs, ha] at h
    | ok fam =>
      cases hd : Flowchart.decorate m fam.scene with
      | error e => simp [hs, ha, hd] at h
      | ok decorated =>
        simp only [hs, ha, hd, Except.ok.injEq] at h
        obtain ⟨hadm, hfam⟩ := Layered.admit_ok ha
        subst h
        exact ⟨fixed, fam, rfl, hadm, hfam, Flowchart.decorate_layoutDump hd⟩

private theorem flowchart_family_valid {m : Model} {r : Layered.FamilyResult}
    (h : Flowchart.family m = .ok r) : HardConstraints r.scene.layoutDump := by
  obtain ⟨_, res, _, hadm, hf, hd⟩ := flowchart_family_spec h
  rw [hd]
  obtain ⟨hids, hdisj, hfix, _⟩ := Layered.layeredAdmissibleB_spec hadm m.options
  exact Layered.PipelineImpl.layoutFamily_valid_of_seams hids hfix hdisj hf

theorem flowchart_layout_spec {m : Model} {r : Layered.FamilyResult}
    (h : Flowchart.layout m = .ok r) :
    ∃ fixed base res, Flowchart.family m = .ok base ∧
      Flowchart.sizes m = .ok fixed ∧
      Layered.layeredAdmissibleB (Flowchart.input m fixed) = true ∧
      Layered.layoutFamily (Flowchart.input m fixed) m.options = .ok res ∧
      base.scene.layoutDump = res.scene.layoutDump ∧ r = Flowchart.choose m base := by
  unfold Flowchart.layout at h
  cases he : Flowchart.family m with
  | error e => rw [he] at h; cases h
  | ok base =>
    rw [he] at h
    obtain ⟨fixed, res, hs, hadm, hf, hd⟩ := flowchart_family_spec he
    exact ⟨fixed, base, res, rfl, hs, hadm, hf, hd, (Except.ok.inj h).symm⟩

private theorem flowchart_chooseFeedback_valid {m : Model} {base : Layered.FamilyResult}
    (hbase : HardConstraints base.scene.layoutDump) :
    HardConstraints (Flowchart.chooseFeedback m base).scene.layoutDump := by
  unfold Flowchart.chooseFeedback
  dsimp only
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

private theorem flowchart_chooseHub_valid {m : Model} {best : Layered.FamilyResult}
    (hbest : HardConstraints best.scene.layoutDump) :
    HardConstraints (Flowchart.chooseHub m best).scene.layoutDump := by
  unfold Flowchart.chooseHub
  dsimp only
  split
  · exact hbest
  · split
    · exact hbest
    · dsimp only
      split
      · rename_i hc
        exact (Validator.check_iff _).mp hc.1
      · exact hbest

theorem flowchart_valid_of_seams
    {m : Model} {r : Layered.FamilyResult}
    (h : Flowchart.layout m = .ok r) :
    HardConstraints r.scene.layoutDump := by
  obtain ⟨_, base, _, hb, _, _, _, _, rfl⟩ := flowchart_layout_spec h
  have hbase := flowchart_family_valid hb
  unfold Flowchart.choose
  split
  · exact hbase
  · exact flowchart_chooseHub_valid (flowchart_chooseFeedback_valid hbase)

end Kinds
end Elegant
