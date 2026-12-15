import VerifiedTalmud.Catalog
/-! 145a:15. It is collectible in court, but only at its time, the giver’s own wedding. The first flag marks the giver’s wedding, the second a claim in court. The baraita says the gift is not subject to the prohibition of interest. The first flag marks a groomsman’s gift, the second a loan. -/
namespace Talmud.GroomsmansGiftReturnedInItsTime
open Catalog

def words : List String := ["שהשושבינות", "נגבית", "בב\"ד:", "ת\"ר", "חמשה", "דברים", "נאמרו", "בשושבינות", "נגבית", "בבית", "דין", "וחוזרת", "בעונתה", "ואין", "בה", "משום", "רבית"]

abbrev mustReturnNow (ownWedding : Bool) (courtClaim : Bool) : Bool := ownWedding && courtClaim
abbrev interestBanned (groomsmanGift loan : Bool) : Bool := loan && !groomsmanGift

theorem textualCase (c : Bool) :
    ((words.drop 8).take 5 = ["נגבית", "בבית", "דין", "וחוזרת", "בעונתה"]) ∧
    (mustReturnNow true true = true ∧ mustReturnNow false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    ((words.drop 13).take 4 = ["ואין", "בה", "משום", "רבית"]) ∧
    (interestBanned true l = false ∧ interestBanned false true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GroomsmansGiftReturnedInItsTime
