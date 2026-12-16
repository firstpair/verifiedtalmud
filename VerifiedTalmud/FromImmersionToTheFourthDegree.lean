import VerifiedTalmud.Catalog
/-! 8b:1. Abba Shaul’s position begins on 8a. Before sunset the immersed person starts at degree one. Degree four disqualifies food but cannot transmit further. Only reachable links are counted. -/
namespace Talmud.FromImmersionToTheFourthDegree
open Catalog

def words : List String := ["תחלה", "לקדש"]

abbrev degree702 (contacts : Nat) := 1 + contacts
abbrev transmits702 (contacts : Nat) := degree702 contacts < 4

theorem textualCase  :
    ((words.drop 0).take 2 = ["תחלה", "לקדש"]) ∧
    ([degree702 1, degree702 2, degree702 3] = [2,3,4]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 0).take 2 = ["תחלה", "לקדש"]) ∧
    (transmits702 n ↔ n < 3) := by
  refine ⟨by decide, ?_⟩
  unfold transmits702 degree702
  omega

end Talmud.FromImmersionToTheFourthDegree
