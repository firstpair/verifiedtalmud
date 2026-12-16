import VerifiedTalmud.Catalog
/-! 101b:23. For an offering left overnight compare remaining daylight with the time required. With a positive requirement, no daylight left means no earlier opportunity. The decisive test here is whether sufficient time was available before nightfall. The least additional time needed to meet that test is the shortfall. -/
namespace Talmud.TheOpportunityBeforeNightfall
open Catalog

def words : List String := ["הכי", "נמי", "קאמר", "לן", "קודם", "שיראה", "לזריקה", "אינו", "מטמא", "טומאת", "אוכלין", "לאחר", "שיראה", "לזריקה", "מטמא", "טומאת", "אוכלין"]

abbrev eligible125 (remaining needed : Nat) := needed ≤ remaining

theorem textualCase (n : Nat) :
    ((words.drop 3).take 8 = ["לן", "קודם", "שיראה", "לזריקה", "אינו", "מטמא", "טומאת", "אוכלין"]) ∧
    (0 < n → ¬ eligible125 0 n) := by
  refine ⟨by decide, ?_⟩
  unfold eligible125
  omega

theorem consequence (r extra n : Nat) :
    ((words.drop 11).take 6 = ["לאחר", "שיראה", "לזריקה", "מטמא", "טומאת", "אוכלין"]) ∧
    (eligible125 (r + extra) n ↔ n - r ≤ extra) := by
  refine ⟨by decide, ?_⟩
  unfold eligible125
  omega

end Talmud.TheOpportunityBeforeNightfall
