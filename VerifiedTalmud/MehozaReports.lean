import VerifiedTalmud.Catalog

namespace Talmud.MehozaReports
open Catalog
set_option autoImplicit false

def notice (p : Person) (outcome : Prop) :=
  (p = «rava» ∧ outcome) ∨ (p = «rav-huna-b-chinana» ∧ ¬outcome)

theorem conflict (r : Prop) :
    notice «rava» r ↔ ¬notice «rav-huna-b-chinana» r := by
  simp [notice,show «rava» ≠ «rav-huna-b-chinana» by decide,
    show «rav-huna-b-chinana» ≠ «rava» by decide]

theorem anonymous (r : Prop) :
    (∃ p, notice p r) ∧
    (∀ p q, notice p r → notice q r → p = q) := by
  constructor
  · by_cases h : r
    · exact ⟨«rava»,.inl ⟨rfl,h⟩⟩
    · exact ⟨«rav-huna-b-chinana»,.inr ⟨rfl,h⟩⟩
  · unfold notice
    grind

end Talmud.MehozaReports
