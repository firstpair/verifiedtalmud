import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 5:4:4. Rabbi Yohanan contrasts collective and itemized liability on Rabbi Yehuda’s account.
MODEL: Read פרוטה as currency despite English detail. Use thirds of a perutah to compare the pooled threshold with independently sufficient items without settling disputed aggregation.
-/
namespace Talmud.GrainThirdsAggregation
open Catalog

def test (v w : Person) (p : Prop) (a b c : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((p ∧ 3≤a+b+c) ∨ (¬p ∧ 3≤a ∧ 3≤b ∧ 3≤c))

theorem criterion (a b c : Nat) (q : test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» False a b c) :
    test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» True a b c ∧ (a+b+c=9 ↔ a=3 ∧ b=3 ∧ c=3) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (a b c : Nat) (h : a+b+c=3) (q : 0<a) (k : 0<b) (l : 0<c) :
    test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» True a b c ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» False a b c ∧ a=b ∧ b=c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.GrainThirdsAggregation
