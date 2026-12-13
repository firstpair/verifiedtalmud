import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 32a:32. Rabbi Simlai derives precedence of praise over requests from Moses’ prayer.
MODEL: Compare a block of praise of positive length l starting at p with the first request at r. Require the entire block to finish before requests begin, using half-open intervals.
-/
namespace Talmud.PraiseBeforePetition
open Catalog

def test (v w : Person) (p l r : Nat) := v=«rabbi-simlai» ∧ w=«moses» ∧ (0<l ∧ p+l≤r)

theorem criterion (p l r d : Nat) (q : test «rabbi-simlai» «moses» p l r) :
    test «rabbi-simlai» «moses» p (l+d) r ↔ d≤r-(p+l) := by
  simp [test,«rabbi-simlai»,«moses»] at * <;> grind

theorem boundary (p l r : Nat) (q : test «rabbi-simlai» «moses» p l r) :
    ¬test «rabbi-simlai» «moses» r l p ∧ p<r := by
  simp [test,«rabbi-simlai»,«moses»] at * <;> grind

end Talmud.PraiseBeforePetition
