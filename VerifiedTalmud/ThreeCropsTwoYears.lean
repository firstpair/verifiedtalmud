import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 30a:6. Rabbi Eliezer allows three crops in two years when sale precedes the new year with produce standing.
MODEL: Represent the three successive crops by nonnegative yields. Compare keeping all three with reserving the last for the seller as proposed. Ignore other deductions and prices.
-/
namespace Talmud.ThreeCropsTwoYears
open Catalog

def test (v : Person) (a b c t : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (t=a+b+c)

theorem criterion (a b c t : Nat) (q : test «rabbi-eliezer-b-hyrcanus» a b c t) :
    (a+b<t ↔ 0<c) ∧ t-(a+b)=c := by
  simp [test] at * <;> grind

theorem boundary (a b c t k : Nat) (q : test «rabbi-eliezer-b-hyrcanus» a b c t) (h : k≤a) :
    test «rabbi-eliezer-b-hyrcanus» (a-k) b (c+k) t ∧ (a-k+b=a+b ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.ThreeCropsTwoYears
