import VerifiedTalmud.Catalog
/-! 58b:4–5. The flags mark that the buyer claims the land was bought from the owner and that it was used for three years before him. With the claim even the first buyer keeps it, so the baraita must mean a case without a claim. The flags mark that the holder is an heir and that the holder is a buyer. The court makes the claim on behalf of either one, so the second buyer keeps the land without claiming. -/
namespace Talmud.SicariusLandAndClaimsForTheBuyer
open Catalog

def paragraph4 : List String := ["ה\"ד", "אי", "דקא", "טעין", "ואמר", "מינך", "זבנה", "אפילו", "ראשון", "נמי", "אי", "דלא", "קא", "טעין", "ואמר", "מינך", "זבנה", "אפילו", "שני", "נמי", "לא"]
def paragraph5 : List String := ["אמר", "רב", "ששת", "לעולם", "דלא", "קא", "טעין", "ליה", "וכגון", "זה", "טוענין", "ליורש", "וטוענין", "ללוקח"]

def words : List String := paragraph4 ++ paragraph5
abbrev keepsByClaim (claimsPurchase ateThreeYears : Bool) : Bool := claimsPurchase && ateThreeYears
abbrev courtArguesFor (isHeir isBuyer : Bool) : Bool := isHeir || isBuyer

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 22).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 1).take 9 = ["אי", "דקא", "טעין", "ואמר", "מינך", "זבנה", "אפילו", "ראשון", "נמי"]) ∧
    (keepsByClaim c t = true ↔ c = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (h b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 6 = ["וכגון", "זה", "טוענין", "ליורש", "וטוענין", "ללוקח"]) ∧
    (courtArguesFor h b = true ↔ h = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.SicariusLandAndClaimsForTheBuyer
