import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 42a:6-7. The corrected version of Rava’s problem puts spontaneous loss before the final act. No remaining hair does not establish performance.
MODEL: Begin with two. Compare physical completion with removing both by the prescribed act, excluding regrowth.
-/
namespace Talmud.InterruptedPair
open Catalog

def test (v : Person) (lost cut : Nat) := v=«rava» ∧ lost+cut=2 ∧ cut=2

theorem distinguish (l c : Nat) (h : l+c=2) :
    ¬test «rava» l c ↔ 0<l := by
  simp [test] at * <;> omega

theorem remaining (l c : Nat) (h : test «rava» l c) :
    l=0 ∧ c>1 := by
  simp [test] at * <;> omega

end Talmud.InterruptedPair
