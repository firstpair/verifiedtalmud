import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 105b:11-12. The sale and gift examples preserve an admission by offering the ox back.
MODEL: Compare unpaid price and unfulfilled gift condition. The owner must be offered return in both examples. Model the stated route to admission only.
-/
namespace Talmud.OxConditionalReturn
open Catalog

def test (sale paid fulfilled offered : Prop) := offered ∧ (sale ∧ ¬paid ∨ ¬sale ∧ ¬fulfilled)

theorem criterion (p f o : Prop) :
    test True p f o ∧ test False p f o ↔ o ∧ ¬p ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (p f o : Prop) :
    (test True p f o ↔ test False p f o) ↔ ¬o ∨ (p ↔ f) := by
  simp [test] at * <;> grind

end Talmud.OxConditionalReturn
