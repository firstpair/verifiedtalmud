import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 89b:13. Rav Huna son of Rav Yehoshua reports one slice to his companion’s eight.
MODEL: Extrapolate the reported ratio to repeated equal rounds for comparison with equal portions. No constant appetite outside this illustration is assumed.
-/
namespace Talmud.BreadSharingRates
open Catalog

def test (v : Person) (a b c : Nat) := v=«rav-huna-b-r-yehoshua» ∧ (b=8*a ∧ c=a+b)

theorem criterion (a b c : Nat) (h : test «rav-huna-b-r-yehoshua» a b c) :
    c=9*a ∧ 2*b-c=7*a := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rav-huna-b-r-yehoshua» a b c) :
    (∃ k : Nat, c=2*k) ↔ a%2=0 := by
  simp [test] at *
  constructor
  · grind
  · intro q
    exact ⟨c/2, by omega⟩

end Talmud.BreadSharingRates
