import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 7:5:1-3. Rabbi Zeira allows moving conditionally designated produce. In the definite case the Hebrew allocates two figs, ten and nine for the second tithe.
MODEL: Assume the condition, disjoint groups and one batch. Only arithmetic of the unallocated balance is tested.
-/
namespace Talmud.ConditionalFigs
open Catalog

def test (v : Person) (total free : Nat) := v=«rav-zera» ∧ total=2+10+9+free

theorem minimum (n k : Nat) :
    (∃ f, test «rav-zera» n f ∧ k≤f) ↔ k+21≤n := by
  constructor
  · rintro ⟨f,h,p⟩; unfold test at h; omega
  · intro h; exact ⟨n-21,by simp [test]; omega⟩

theorem twoLots (n m a b : Nat) (x : test «rav-zera» n a) (y : test «rav-zera» m b) :
    test «rav-zera» (n+m) (a+b+21) ∧ ¬test «rav-zera» (n+m) (a+b) := by
  simp [test] at * <;> omega

end Talmud.ConditionalFigs
