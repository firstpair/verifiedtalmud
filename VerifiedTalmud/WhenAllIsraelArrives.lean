import VerifiedTalmud.Catalog
/-! 41b:1. The question on 41a concerns the timing of the assembly. Treat zero as the opening and count through the final day. The arrival phrase restricts the remaining candidates to the opening. In a festival with a distinct last day, that last day satisfies the broader description but fails the arrival condition. -/
namespace Talmud.WhenAllIsraelArrives
open Catalog

def words : List String := ["מאתחלתא", "דמועד"]

abbrev festival904 (last day : Nat) := day ≤ last
abbrev arrival904 (last day : Nat) := festival904 last day ∧ day = 0

theorem textualCase (last d : Nat) :
    ((words.drop 0).take 2 = ["מאתחלתא", "דמועד"]) ∧
    (arrival904 last d ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold arrival904 festival904
  omega

theorem consequence (last : Nat) :
    ((words.drop 0).take 2 = ["מאתחלתא", "דמועד"]) ∧
    (0 < last → festival904 last last ∧ ¬ arrival904 last last) := by
  refine ⟨by decide, ?_⟩
  unfold arrival904 festival904
  omega

end Talmud.WhenAllIsraelArrives
