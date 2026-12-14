import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 10a:12. Rabbi Yehuda’s series of stronger things moves from stone and iron through fire and water to clouds and wind.
MODEL: Test a strict numerical ranking for the first six links in the English reading. It is a conditional ordering exercise, not an assumption of transitivity for every physical interaction.
-/
namespace Talmud.StrengthChainReading
open Catalog

def test (v : Person) (s i f u c d : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (s<i ∧ i<f ∧ f<u ∧ u<c ∧ c<d)

theorem criterion (s i f u c d : Nat) (h : test «rabbi-yehudah-b-ilai» s i f u c d) :
    s+5≤d ∧ s+2≤f ∧ f+3≤d := by
  simp [test] at * <;> grind

theorem boundary (s i f u c d : Nat) (h : test «rabbi-yehudah-b-ilai» s i f u c d) (q : d=s+5) :
    f=s+2 ∧ c=d-1 ∧ i+2=u := by
  simp [test] at * <;> grind

end Talmud.StrengthChainReading
