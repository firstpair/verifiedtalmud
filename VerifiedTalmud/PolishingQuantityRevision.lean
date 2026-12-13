import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 141b:3-5. The report of Rav Hisda’s limit is revised from purpose to amount.
MODEL: Among amounts sufficient for polishing, compare a purpose test with a quantity below the tanning threshold. Ignore other impediments.
-/
namespace Talmud.PolishingQuantityRevision
open Catalog

def test (v : Person) (r i : Prop) (q t : Nat) := v=«rav-chisda» ∧ ((r ∧ q<t ∨ ¬r ∧ i))

theorem criterion (i : Prop) (q t : Nat) :
    (test «rav-chisda» False i q t ↔ test «rav-chisda» True i q t) ↔ (i ↔ q<t) := by
  simp [test] at * <;> grind

theorem boundary (i : Prop) (q t : Nat) :
    test «rav-chisda» False i q t ∧ test «rav-chisda» True i q t ∧ ¬test «rav-chisda» True i (q+1) t ↔ i ∧ q+1=t := by
  simp [test] at * <;> grind

end Talmud.PolishingQuantityRevision
