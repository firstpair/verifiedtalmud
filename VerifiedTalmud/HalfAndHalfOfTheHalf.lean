import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:12. Count the offspring in quarters. He took his own half and half of his partner’s half. Abaye asks who divided for him, and adds that the local custom was to go on raising the young. -/
namespace Talmud.HalfAndHalfOfTheHalf
open Catalog

def words : List String := ["רב", "מנשיא", "בר", "גדא", "שקל", "מחצה", "שלו", "וחצי", "מחצה", "בשל", "חבירו", "אתא", "לקמיה", "דאביי", "א\"ל", "מאן", "פלג", "לך", "ועוד", "מקום", "שנהגו", "לגדל", "הוא", "ותנן", "מקום", "שנהגו", "לגדל", "יגדילו"]

abbrev divisionStands (partnerOrCourtPresent customAllowsNow : Bool) := partnerOrCourtPresent && customAllowsNow

def inPassage (p : Person) : Bool :=
  if p = «rav-menashya-b-gada» then decide ((words.drop 1).take 3 = ["מנשיא", "בר", "גדא"]) else
  if p = «abaye» then decide ((words.drop 12).take 2 = ["לקמיה", "דאביי"]) else
  false

theorem textualCase (whole own extra : Nat) :
    (inPassage «rav-menashya-b-gada» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 7 = ["שקל", "מחצה", "שלו", "וחצי", "מחצה", "בשל", "חבירו"]) ∧
    (whole = 4 → own = whole / 2 → extra = (whole - own) / 2 → own + extra = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p c : Bool) :
    (inPassage «rav-menashya-b-gada» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 3 = ["מאן", "פלג", "לך"]) ∧
    (divisionStands false c = false ∧ divisionStands p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.HalfAndHalfOfTheHalf
