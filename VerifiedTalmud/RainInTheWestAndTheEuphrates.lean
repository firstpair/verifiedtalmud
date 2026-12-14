import VerifiedTalmud.Catalog
/-! 40a:11. The first flag selects Rav’s view; the others say rain fell in the west and the river is fed from its banks. For Rav the Euphrates witnesses rain in the Land of Israel. For Shmuel a river is blessed from its banks: the rise follows the second flag. -/
namespace Talmud.RainInTheWestAndTheEuphrates
open Catalog

def words : List String := ["ואמר", "רבין", "אמר", "רב", "מטרא", "במערבא", "סהדא", "רבה", "פרת", "ופליגא", "דשמואל", "דאמר", "שמואל", "נהרא", "מכיפיה", "מתבריך", "ופליגא", "דשמואל", "אדשמואל", "דאמר", "שמואל", "אין", "המים", "מטהרין", "בזוחלין"]

abbrev riseFrom (rav rainWest fromBanks : Bool) : Bool := if rav then rainWest else fromBanks

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 1).take 1 = ["רבין"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["מטרא", "במערבא", "סהדא", "רבה", "פרת"]) ∧
    (riseFrom true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 3 = ["נהרא", "מכיפיה", "מתבריך"]) ∧
    (riseFrom false a b = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RainInTheWestAndTheEuphrates
