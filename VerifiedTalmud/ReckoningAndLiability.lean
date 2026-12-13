import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 32b:5. Rava and Rabbi Yohanan distinguish double reckoning from a single liability.
MODEL: Aggregate independent cases of this precise kind with ordinary single cases under explicit additivity. This does not decide overlap across events.
-/
namespace Talmud.ReckoningAndLiability
open Catalog

def test (v w : Person) (d s r l : Nat) := v=«rava» ∧ w=«rabbi-yochanan-b-napacha» ∧ (r=2*d+s ∧ l=d+s)

theorem criterion (d s r l : Nat) (h : test «rava» «rabbi-yochanan-b-napacha» d s r l) :
    r-l=d ∧ 2*l-r=s := by
  simp [test,«rava»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d s r l : Nat) (h : test «rava» «rabbi-yochanan-b-napacha» d s r l) :
    l≤r ∧ r≤2*l ∧ (r=2*l ↔ s=0) := by
  simp [test,«rava»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ReckoningAndLiability
