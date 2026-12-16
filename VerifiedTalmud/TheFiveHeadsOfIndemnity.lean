import VerifiedTalmud.Catalog
/-! 86a:1. Read with the preceding page. Distinguish damage from pain, treatment, lost time and humiliation. Amounts are nonnegative and no award is fixed here. The quoted liability covers all five heads. Arithmetic alone cannot decide whether the later proposed temporary injury is the case of the quotation. -/
namespace Talmud.TheFiveHeadsOfIndemnity
open Catalog

def words : List String := ["חייב", "בכולן"]

abbrev total500 (damage pain healing time shame : Nat) := damage + pain + healing + time + shame

theorem textualCase (d p h t s : Nat) :
    ((words.drop 0).take 1 = ["חייב"]) ∧
    (total500 d p h t s - total500 0 p h t s = d) := by
  refine ⟨by decide, ?_⟩
  unfold total500
  omega

theorem consequence (d p h t s : Nat) :
    ((words.drop 1).take 1 = ["בכולן"]) ∧
    (total500 d p h t s = total500 0 p h t s ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold total500
  omega

end Talmud.TheFiveHeadsOfIndemnity
