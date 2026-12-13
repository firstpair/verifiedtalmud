import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 100a:6-8. Rav Nahman distinguishes valuation error from a mere preference about the location of the orphans’ shares, where Shmuel allows protest.
MODEL: Fix equal entitlements and a proposed equal division. Compare purely locational objections after maturity in the absence of valuation error. Track whether each reading bars the protest.
-/
namespace Talmud.OrphanPartitionLocations
open Catalog

def test (v : Person) (d : Prop) (a b : Nat) := a=b ∧ d ∧ v=«rav-nachman-b-yaakov»

theorem criterion (d : Prop) (a b : Nat) :
    (test «rav-nachman-b-yaakov» d a b ∧ ¬test «shmuel-(amora)» d a b) ↔ d ∧ a+b=2*a := by
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> grind

theorem boundary (d : Prop) (a b k : Nat) (h : test «rav-nachman-b-yaakov» d a b) (q : k≤b) :
    test «rav-nachman-b-yaakov» d (a+k) (b-k) ↔ k=0 := by
  simp [test] at * <;> grind

end Talmud.OrphanPartitionLocations
