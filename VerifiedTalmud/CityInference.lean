import VerifiedTalmud.Catalog
import VerifiedTalmud.BundledLeaf
/-! 6b:5–6 with the objections on 7a. Combine the two separate tests for the scope of Joshua ben Zeruz’s report of Meir’s meal. Include the explicit territorial premise in the inference to Rabbi’s conclusion. -/
namespace Talmud.CityInference
open Catalog

open BundledLeaf
def supports (judge : Person) (r : Record) (w e : Person) (bridge : Prop) :=
  judge = «rabi» ∧ ∀ localExempt cityExempt : Prop, explains r w e localExempt →
    (bridge → localExempt → cityExempt) → cityExempt

theorem stages (r : Record) (b : Prop) :
    supports «rabi» r «joshua-b-zeruz» «rabbi-meir» b ↔ entails r «joshua-b-zeruz» «rabbi-meir» ∧ b := by
  constructor
  · intro h
    exact ⟨fun p e => h.2 p p e (fun _ x => x),
      h.2 True b (Or.inl trivial) (fun hb _ => hb)⟩
  · rintro ⟨localResult, hb⟩
    exact ⟨rfl, fun p _ e f => f hb (localResult p e)⟩

theorem lastStep (r : Record) (b : Prop) (hb : r.bundled)
    (hi : ¬ r.inadvertent «rabbi-meir») (hd : ¬ r.remote «rabbi-meir») :
    supports «rabi» r «joshua-b-zeruz» «rabbi-meir» b ↔ ¬ r.unseen «joshua-b-zeruz» «rabbi-meir» ∧ b := by
  rw [stages,final_objection r hb hi hd]

theorem independent : ∃ r, entails r «joshua-b-zeruz» «rabbi-meir» ∧ ¬ supports «rabi» r «joshua-b-zeruz» «rabbi-meir» False := by
  refine ⟨⟨True,fun _ => False,fun _ => False, fun _ _ => False⟩,?_⟩
  simp [stages,needed]

end Talmud.CityInference
