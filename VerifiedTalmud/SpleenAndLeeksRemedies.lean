import VerifiedTalmud.Catalog
/-! 44b:11–12. The first flag says the food is leeks (otherwise spleen), the second that the effect on the teeth is meant (otherwise on the intestines). Spleen is good for the teeth and bad for the intestines, so one chews it and spits it out. Leeks are bad for the teeth and good for the intestines, so one boils and swallows them. -/
namespace Talmud.SpleenAndLeeksRemedies
open Catalog

def paragraph11 : List String := ["אמר", "מר", "טחול", "יפה", "לשינים", "וקשה", "לבני", "מעים", "מאי", "תקנתיה", "נלעסיה", "ונשדייה"]
def paragraph12 : List String := ["כרישין", "קשין", "לשינים", "ויפין", "לבני", "מעים", "מאי", "תקנתיה", "לשלקינהו", "ונבלעינהו"]

def words : List String := paragraph11 ++ paragraph12
abbrev good (leek teeth : Bool) : Bool := leek != teeth

theorem textualCase  :
    ((words.drop 8).take 4 = ["מאי", "תקנתיה", "נלעסיה", "ונשדייה"]) ∧
    (good false true = true ∧ good false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["מאי", "תקנתיה", "לשלקינהו", "ונבלעינהו"]) ∧
    (good true false = true ∧ good true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpleenAndLeeksRemedies
