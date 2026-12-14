import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 60b:14-16. Bar Padda correlates offerings with purity while Rabbi Oshaya disputes the strongest case.
MODEL: Use ordered labels zero through two for exemption, provisional and definite liability and for pure, suspended and impure respectively. Restrict Oshaya to the reported endpoint.
-/
namespace Talmud.HandledPurityScale
open Catalog

def test (v : Person) (x y : Nat) := v=«bar-padda» ∧ x≤2 ∧ x=y ∨ v=«rabbi-oshaya» ∧ x=2 ∧ y=1

theorem criterion (x y : Nat) (h : test «rabbi-oshaya» x y) :
    ¬test «bar-padda» x y ∧ test «bar-padda» (x-1) y := by
  simp [test,«bar-padda»,«rabbi-oshaya»] at * <;> grind

theorem boundary (x y : Nat) (h : test «bar-padda» x y) :
    (∃ z, test «rabbi-oshaya» z y) ↔ x=1 := by
  simp [test,«bar-padda»,«rabbi-oshaya»] at * <;> grind

end Talmud.HandledPurityScale
