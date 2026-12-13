import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 63b:18-21. Rava follows Rabbi Yehuda and reconciles his two statements by using the same period rather than an additional one.
MODEL: Represent consecutive periods as ordered indices. The broader hypothesis includes the preceding period as well as the designated one. No inference about the duration of a natural day.
-/
namespace Talmud.ClosePeriodInterpretation
open Catalog

def test (v w : Person) (b : Prop) (d p : Nat) := v=«rava» ∧ w=«rabbi-yehudah-b-ilai» ∧ (p=d ∨ b ∧ p+1=d)

theorem criterion (d p : Nat) :
    test «rava» «rabbi-yehudah-b-ilai» True d p ∧ ¬test «rava» «rabbi-yehudah-b-ilai» False d p ↔ p+1=d := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (d p q : Nat) (h : test «rava» «rabbi-yehudah-b-ilai» True d p) (k : test «rava» «rabbi-yehudah-b-ilai» True d q) (a : p<q) :
    test «rava» «rabbi-yehudah-b-ilai» False d q ∧ ¬test «rava» «rabbi-yehudah-b-ilai» False d p ∧ q=p+1 := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ClosePeriodInterpretation
