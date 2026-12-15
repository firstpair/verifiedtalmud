import VerifiedTalmud.Catalog
/-! 29b:2–3. The first flag says the lamb is already in her ownership, the second that she offered it before the intercourse. One consecrates only what is in his possession, so an unacquired lamb cannot be offered. He said it is hers at the time of intercourse, but if she needs it, from now; she offered it first, so it is permitted. -/
namespace Talmud.LambGivenToAProstituteBeforeIntercourse
open Catalog

def paragraph2 : List String := ["ואלא", "דאמר", "לה", "לא", "ניקני", "ליך", "עד", "שעת", "ביאה", "מי", "מציא", "מקרבה", "ליה", "(ויקרא", "כז,", "יד)", "איש", "כי", "יקדיש", "את", "ביתו", "קדש", "לה'", "אמר", "רחמנא", "מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]
def paragraph3 : List String := ["לא", "צריכא", "דאמר", "לה", "לא", "מקניה", "לך", "עד", "שעת", "ביאה", "ואי", "מצטריך", "לך", "ניקני", "לך", "מעכשיו"]

def words : List String := paragraph2 ++ paragraph3
abbrev permittedLamb (ownedByHer offeredBefore : Bool) : Bool := ownedByHer && offeredBefore

theorem textualCase (b : Bool) :
    ((words.drop 25).take 6 = ["מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]) ∧
    (permittedLamb false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 41).take 6 = ["ואי", "מצטריך", "לך", "ניקני", "לך", "מעכשיו"]) ∧
    (permittedLamb true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LambGivenToAProstituteBeforeIntercourse
