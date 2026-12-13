import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 44b:6. Rabbi Yose bar Hanina interprets Sigron by the claim that once closure occurs there is no reopening.
MODEL: Model an initial closure at c persisting at every sampled moment t. This is an abstraction of the reported interpretation, not an assertion about other angelic roles.
-/
namespace Talmud.SigronClosureInvariant
open Catalog

def test (v : Person) (c t : Nat) := v=«rabbi-yose-b-chanina» ∧ (c≤t)

theorem criterion (c t u : Nat) (q : test «rabbi-yose-b-chanina» c t) (_h : t≤u) :
    test «rabbi-yose-b-chanina» c u ∧ ¬(u<c) := by
  simp [test] at * <;> omega

theorem boundary (c t k : Nat) (_h : ¬test «rabbi-yose-b-chanina» c t) :
    test «rabbi-yose-b-chanina» c (t+k) ↔ c-t≤k := by
  simp [test] at * <;> omega

end Talmud.SigronClosureInvariant
