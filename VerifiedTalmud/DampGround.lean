import VerifiedTalmud.Catalog
/-! 78a:7. Compare two moisture criteria for the named restriction, assuming secondary transfer requires initial wetness. No claim about the physical measurement of either test. -/
namespace Talmud.DampGround
open Catalog

def restricted (who : Person) (wet transfer : Prop) :=
  (who = «rabbi-yehoshua-b-levi» ∧ wet) ∨ (who = «abaye» ∧ transfer)

theorem narrower (w t : Prop) (h : t → w) :
    restricted «abaye» w t → restricted «rabbi-yehoshua-b-levi» w t := by
  simp [restricted,show «abaye» ≠ «rabbi-yehoshua-b-levi» by decide,show «rabbi-yehoshua-b-levi» ≠ «abaye» by decide] <;> exact h

theorem difference (w t : Prop) :
    restricted «rabbi-yehoshua-b-levi» w t ∧ ¬ restricted «abaye» w t ↔ w ∧ ¬ t := by
  have d : «abaye» ≠ «rabbi-yehoshua-b-levi» := by decide
  simp [restricted,d,Ne.symm d]

end Talmud.DampGround
