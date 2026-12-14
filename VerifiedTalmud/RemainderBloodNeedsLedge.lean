import VerifiedTalmud.Catalog
/-! 81a:5–6. The first flag marks the final portion of the sin offering’s blood. Rav Yosef cites Rav Yehuda that the remainder must be poured on the ledge of the base. -/
namespace Talmud.RemainderBloodNeedsLedge
open Catalog

def paragraph5 : List String := ["אמר", "אביי", "לא", "שנו", "אלא", "תחלת", "חטאת", "ועולה"]
def paragraph6 : List String := ["אבל", "סוף", "חטאת", "[ועולה]", "דברי", "הכל", "מקום", "עולה", "מקום", "שיריים", "א\"ל", "רב", "יוסף", "הכי", "אמר", "רב", "יהודה", "שירים", "צריכין", "איצטבא"]

def words : List String := paragraph5 ++ paragraph6
abbrev disputed (finalPortion abayeView : Bool) := !(finalPortion && abayeView)
abbrev samePlace (remainderNeedsLedge burntOfferingOnWall : Bool) := !(remainderNeedsLedge && burntOfferingOnWall)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 2 = ["רב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 6 = ["לא", "שנו", "אלא", "תחלת", "חטאת", "ועולה"]) ∧
    (disputed f true = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 25).take 3 = ["שירים", "צריכין", "איצטבא"]) ∧
    (samePlace n true = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RemainderBloodNeedsLedge
