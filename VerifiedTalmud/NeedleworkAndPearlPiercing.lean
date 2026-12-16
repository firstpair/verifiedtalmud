import VerifiedTalmud.Catalog
/-! 40b:1. Abaye’s comparison begins on 40a. The thirty sela in the ox case are independent of the skill assigned to the worker. The separate statutory sum in the case under discussion is fifty sela. The comparison concerns invariance under differences of status, without deciding additional damages. -/
namespace Talmud.NeedleworkAndPearlPiercing
open Catalog

def words : List String := ["מעשה", "מחט", "שלשים"]

abbrev fixed645 (slaveCase : Bool) (_skill : Nat) := if slaveCase then 30 else 50

theorem textualCase (n m : Nat) :
    ((words.drop 0).take 3 = ["מעשה", "מחט", "שלשים"]) ∧
    (fixed645 true n = 30 ∧ fixed645 true n = fixed645 true m) := by
  refine ⟨by decide, ?_⟩
  simp [fixed645]

theorem consequence (a b c : Nat) :
    ((words.drop 0).take 3 = ["מעשה", "מחט", "שלשים"]) ∧
    (fixed645 false a = fixed645 false b ∧ fixed645 false a - fixed645 true c = 20) := by
  refine ⟨by decide, ?_⟩
  simp [fixed645]

end Talmud.NeedleworkAndPearlPiercing
