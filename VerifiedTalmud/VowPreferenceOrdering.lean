import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 1:1:13. Meir ranks fulfillment above abstention and abstention above default. The competing reading prefers abstention.
MODEL: Use strict ordinal ranks. Require the common comparison to default and leave the other report’s ordering of fulfillment and default unspecified.
-/
namespace Talmud.VowPreferenceOrdering
open Catalog

def test (v : Person) (other : Prop) (none paid defaultRank : Nat) := v=«rabbi-meir» ∧ defaultRank<none ∧ (other ∧ paid<none ∨ ¬other ∧ none<paid)

theorem criterion (n p d : Nat) (_h : test «rabbi-meir» False n p d) :
    d<p ∧ ¬test «rabbi-meir» True n p d := by
  simp [test] at * <;> grind

theorem boundary (p d : Nat) :
    (∃ n, test «rabbi-meir» False n p d) ↔ d+2≤p := by
  constructor
  · rintro ⟨n,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨d+1,by simp [test] <;> omega⟩

end Talmud.VowPreferenceOrdering
