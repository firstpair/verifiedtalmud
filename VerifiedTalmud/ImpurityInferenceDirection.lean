import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 46b:5-8. Rava prefers extending the dispute to both impurity settings by denying the food clause where the personal clause is absent.
MODEL: Let f and p represent applicability of the food and personal clauses respectively. Toggle adding the forward reading in the earlier report to Rava’s negative inference. No names are supplied for the unidentified pairs.
-/
namespace Talmud.ImpurityInferenceDirection
open Catalog

def test (v : Person) (c f p : Prop) := v=«rava» ∧ ((¬p → ¬f) ∧ (c → f → p))

theorem criterion (f p : Prop) :
    (test «rava» False f p ↔ test «rava» True f p) ∧ (test «rava» False f p ↔ (f → p)) := by
  simp [test] at * <;> grind

theorem boundary (f p : Prop) :
    test «rava» True f p ∧ ¬(p → f) ↔ p ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.ImpurityInferenceDirection
