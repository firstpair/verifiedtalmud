import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:9:5. Rabbi Haggai objects to reading the repeated number two as requiring equality of litigant status.
MODEL: Let g and o denote respectively a difference in convert and orphan status. Let e impose equality on both dimensions and p mean the pairing can litigate. Test necessity alone.
-/
namespace Talmud.LitigantEqualityCounterexample
open Catalog

def test (v : Person) (g o e p : Prop) := v=«rabbi-haggai» ∧ ((e ∧ p → ¬g ∧ ¬o))

theorem criterion (g o e : Prop) (q : test «rabbi-haggai» g o e True) (k : g ∨ o) :
    ¬e ∧ test «rabbi-haggai» o g e True := by
  simp [test] at * <;> grind

theorem boundary (g o : Prop) :
    test «rabbi-haggai» g o True True ∧ test «rabbi-haggai» (¬g) o True True ↔ False := by
  simp [test] at * <;> grind

end Talmud.LitigantEqualityCounterexample
