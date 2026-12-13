import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:14:3. Rabbi Eliezer favors four applications and Rabbi Yehoshua one when those requirements are mixed.
MODEL: Count shortfall from four and excess over one as competing numerical objectives rather than weights of transgression.
-/
namespace Talmud.OneFourMixture
open Catalog

def test (v : Person) (n x : Nat) := (v=«rabbi-eliezer-b-hyrcanus» ∧ n=4 ∧ x=n-1) ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ n=1 ∧ x=4-n)

theorem criterion (a b x y : Nat) (h : test «rabbi-eliezer-b-hyrcanus» a x) (k : test «rabbi-yehoshua-b-hananyah» b y) :
    x=y ∧ a-b=x := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (a b x n : Nat) (h : test «rabbi-eliezer-b-hyrcanus» a x) (k : test «rabbi-yehoshua-b-hananyah» b x) (p : b≤n) (q : n≤a) :
    a-n+(n-b)=x ∧ (a-n>0 ∨ n-b>0) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.OneFourMixture
