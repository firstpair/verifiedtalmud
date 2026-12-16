import VerifiedTalmud.Catalog
/-! 56a:13–14. The first objection concerns the particular atonement of the sin offering. Test whether a feature missing from the guilt offering could be common to all three proposed sources. Take the sin and guilt offerings as most sacred. The final clause relies on the burnt offering sharing the same classification. -/
namespace Talmud.TheCommonObjectionToTheNorthernAnalogy
open Catalog

def paragraph13 : List String := ["מחטאת", "מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"]
def paragraph14 : List String := ["מאשם", "מה", "לאשם", "שכן", "קדשי", "קדשים", "מכולהו", "נמי", "שכן", "קדשי", "קדשים"]

def words : List String := paragraph13 ++ paragraph14
abbrev common110 (sin guilt burnt : Bool) := sin && guilt && burnt

theorem textualCase (s b : Bool) :
    ((words.drop 0).take 8 = ["מחטאת", "מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"] ∧
     (words.drop 8).take 6 = ["מאשם", "מה", "לאשם", "שכן", "קדשי", "קדשים"]) ∧
    (common110 s false b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 11).take 3 = ["שכן", "קדשי", "קדשים"] ∧
     (words.drop 14).take 5 = ["מכולהו", "נמי", "שכן", "קדשי", "קדשים"]) ∧
    (common110 true true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheCommonObjectionToTheNorthernAnalogy
