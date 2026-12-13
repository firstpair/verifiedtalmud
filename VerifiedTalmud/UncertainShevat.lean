import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 15a:13-15. The Gemara answers the inference from Rabbi Akiva’s double tithe with uncertainty over Beit Hillel’s date.
MODEL: Compare possible tree-year assignments on positive dates in Shevat, assuming the two dates are one and fifteen. Model disagreement of assignments only.
-/
namespace Talmud.UncertainShevat
open Catalog

def test (v : Person) (day cutoff : Nat) := v=«rabbi-akiva» ∧ cutoff≤day

theorem window (n : Nat) :
    test «rabbi-akiva» n 1 ∧ ¬test «rabbi-akiva» n 15 ↔ 1≤n ∧ n≤14 := by
  simp [test] at * <;> omega

theorem underdetermined (a b : Nat) (h : 1≤a) (_k : 1≤b) :
    test «rabbi-akiva» 1 a ∧ ¬test «rabbi-akiva» 1 b ↔ a=1 ∧ 1<b := by
  simp [test] at * <;> omega

end Talmud.UncertainShevat
