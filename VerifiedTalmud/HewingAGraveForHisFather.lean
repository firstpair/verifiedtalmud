import VerifiedTalmud.Catalog
/-! 48a:10–12. The first flag says the grave was prepared for his father; the second that the father was buried elsewhere. Then the son may never be buried in it, out of respect for his father. The first flag says the object is a grave; the second that it is only hewn stones. Mere designation, like spinning yarn for weaving, would not bar stones, yet Rabban Shimon ben Gamliel bars them, so the reason is the father’s honor. -/
namespace Talmud.HewingAGraveForHisFather
open Catalog

def paragraph10 : List String := ["ת\"ש", "החוצב", "קבר", "לאביו", "והלך", "וקברו", "בקבר", "אחר", "הרי", "זה", "לא", "יקבר", "בו", "עולמית", "התם", "משום", "כבוד", "אביו"]
def paragraph11 : List String := ["הכי", "נמי", "מסתברא", "דקתני", "סיפא", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "החוצב", "אבנים", "לאביו", "והלך", "וקברו", "במקום", "אחר", "הרי", "זה", "לא", "יקבר", "בהן", "עולמית"]
def paragraph12 : List String := ["אי", "אמרת", "בשלמא", "משום", "כבוד", "אביו", "שפיר", "אלא", "אי", "אמרת", "משום", "הזמנה", "טווי", "לאריגה", "מי", "איכא", "למאן", "דאמר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sonBarred (preparedForFather fatherBuriedElsewhere : Bool) : Bool := preparedForFather && fatherBuriedElsewhere
abbrev barredByDesignation (isGrave isHewnStones : Bool) : Bool := isGrave && !isHewnStones

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 23).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 13 = ["החוצב", "קבר", "לאביו", "והלך", "וקברו", "בקבר", "אחר", "הרי", "זה", "לא", "יקבר", "בו", "עולמית"]) ∧
    (sonBarred true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 49).take 11 = ["אלא", "אי", "אמרת", "משום", "הזמנה", "טווי", "לאריגה", "מי", "איכא", "למאן", "דאמר"]) ∧
    (barredByDesignation g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.HewingAGraveForHisFather
