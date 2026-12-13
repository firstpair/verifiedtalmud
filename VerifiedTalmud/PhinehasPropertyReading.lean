import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 8:5:6. The reference to Phinehas’s holding rather than his father’s parallels the inference from Jair’s holdings.
MODEL: Model the passage’s counterfactual argument only. Without biblical inheritance from a wife, both holdings should be ascribed to the fathers. Let p and j assert ascription to the respective sons and b biblical status.
-/
namespace Talmud.PhinehasPropertyReading
open Catalog

def test (v : Person) (b p j : Prop) := v=«pinchas» ∧ ((¬b → ¬p) ∧ (¬b → ¬j))

theorem criterion (b p j : Prop) (q : test «pinchas» b p j) (h : p ∨ j) :
    b ∧ test «pinchas» b j p := by
  simp [test] at * <;> grind

theorem boundary (p j : Prop) :
    test «pinchas» True p j ∧ test «pinchas» False p j ↔ ¬p ∧ ¬j := by
  simp [test] at * <;> grind

end Talmud.PhinehasPropertyReading
