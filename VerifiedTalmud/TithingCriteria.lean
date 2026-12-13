import VerifiedTalmud.Catalog
/-! 47b:5. Compare the tests applied in Rava’s reply. Treat purity of ordinary food and proper tithing as independent predicates, not claims about a population. -/
namespace Talmud.TithingCriteria
open Catalog

def excluded (criterion : Person) (pure tithed : Prop) :=
  (criterion = «rabbi-meir» ∧ ¬ pure) ∨ (criterion = «rava» ∧ ¬ tithed)

theorem disagreement (p t : Prop) :
    excluded «rabbi-meir» p t ∧ ¬ excluded «rava» p t ↔ ¬p ∧ t := by
  have h : «rabbi-meir» ≠ «rava» := by decide
  simp [excluded,h,Ne.symm h]

theorem insufficient : ¬ ∃ f : Prop → Prop, ∀ p t : Prop, f p ↔ excluded «rava» p t := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h True False
  simp [excluded] at a b
  exact a b

end Talmud.TithingCriteria
