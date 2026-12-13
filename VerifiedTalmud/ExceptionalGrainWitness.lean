import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 119b:13-14. The exceptional wheat of Shimon ben Shetah’s time answers both the row and single-grain challenges.
MODEL: Use the named era as provenance rather than as a speaker. Split a row into one grain and the rest and compare with an egg measure in common units.
-/
namespace Talmud.ExceptionalGrainWitness
open Catalog

def test (v : Person) (g r e : Nat) := v=«shimon-b-shetach» ∧ (e≤g+r)

theorem criterion (g r e : Nat) :
    test «shimon-b-shetach» g r e ∧ ¬test «shimon-b-shetach» g 0 e ↔ g<e ∧ e-g≤r := by
  simp [test] at * <;> grind

theorem boundary (g r e : Nat) (h : test «shimon-b-shetach» g 0 e) :
    test «shimon-b-shetach» g r e ∧ g+r-e=g-e+r := by
  simp [test] at * <;> grind

end Talmud.ExceptionalGrainWitness
