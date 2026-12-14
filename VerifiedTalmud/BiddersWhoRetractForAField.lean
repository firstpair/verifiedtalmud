import VerifiedTalmud.Catalog
/-! 27a:15–16. The numbers are his bid and the next lower bid. Bids of ten, twenty, thirty, forty and fifty sela were made; if the fifty bidder retracts, ten is taken from him and the forty bidder redeems the field. Each retraction down the line costs ten; if the ten bidder retracts, the field is sold at its value and the shortfall from ten is collected from him. The sale value seven is illustrative. -/
namespace Talmud.BiddersWhoRetractForAField
open Catalog

def paragraph15 : List String := ["מתני׳", "אמר", "אחד", "הרי", "היא", "שלי", "בעשר", "סלעים", "ואחד", "אומר", "בעשרים", "ואחד", "אומר", "בשלשים", "ואחד", "אומר", "בארבעים", "ואחד", "אומר", "בחמשים", "חזר", "בו", "של", "חמשים", "ממשכנין", "מנכסיו", "עד", "עשר", "חזר", "בו", "של", "ארבעים", "ממשכנין", "מנכסיו", "עד", "עשר"]
def paragraph16 : List String := ["חזר", "בו", "של", "שלשים", "ממשכנין", "מנכסיו", "עד", "עשר", "חזר", "בו", "של", "עשרים", "ממשכנין", "מנכסיו", "עד", "עשר", "חזר", "בו", "של", "עשר", "מוכרין", "אותו", "בשוויו", "ונפרעין", "משל", "עשר", "את", "המותר"]

def words : List String := paragraph15 ++ paragraph16
abbrev forfeit (retractedBid nextBid : Nat) : Nat := retractedBid - nextBid

theorem textualCase  :
    ((words.drop 20).take 8 = ["חזר", "בו", "של", "חמשים", "ממשכנין", "מנכסיו", "עד", "עשר"]) ∧
    (forfeit 50 40 = 10 ∧ forfeit 40 30 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 52).take 7 = ["חזר", "בו", "של", "עשר", "מוכרין", "אותו", "בשוויו"]) ∧
    (forfeit 20 10 = 10 ∧ forfeit 10 7 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BiddersWhoRetractForAField
