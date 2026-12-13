import VerifiedTalmud.Catalog

namespace Talmud.DilutionOrder
open Catalog

/- SOURCE: Berakhot 25b:13–15.
MODELING: Model the two accounts of the disagreement about dilution. Use integral units with q units per quarter-log. Positive water suffices under the lower standard. Exclude zero water even when the nominal threshold is zero. -/

def adequate (p : Person) (zakkai afterWater : Prop) (q n : Nat) :=
  0<n ∧ (((p=«rav-nachman-b-yaakov» ∧ zakkai ∧ afterWater) ∨ (p=«rav-yosef-b-chiyya» ∧ (zakkai ∨ afterWater))) → q≤n)

theorem difference (z a : Prop) (q n : Nat) : (adequate «rav-nachman-b-yaakov» z a q n ∧ ¬adequate «rav-yosef-b-chiyya» z a q n) ↔ (0<n ∧ n<q ∧ ¬(z ↔ a)) := by
  have h : «rav-nachman-b-yaakov» ≠ «rav-yosef-b-chiyya» := by decide
  unfold adequate; grind

theorem both (q n : Nat) (h : 0<q) : (∀ z a : Prop, adequate «rav-nachman-b-yaakov» z a q n ∧ adequate «rav-yosef-b-chiyya» z a q n) ↔ q≤n := by
  constructor
  · intro k; specialize k True True; unfold adequate at k; grind
  · unfold adequate; grind

end Talmud.DilutionOrder
