import VerifiedTalmud.Catalog
/-! 27b:8–9. Use Elai’s stated teacher to select the Mishnaic Elai. Represent presence at home by remaining there or returning that day. Test the visit and household requirements together under the same-day distinction. -/
namespace Talmud.VisitingTheTeacherAndReturningHome
open Catalog

def paragraph8 : List String := ["ת\"ר", "מעשה", "בר'", "אלעאי", "שהלך", "להקביל", "פני", "ר'", "אליעזר", "רבו", "בלוד", "ברגל", "אמר", "לו", "אלעאי", "אינך", "משובתי", "הרגל", "שהיה", "ר'", "אליעזר", "אומר", "משבח", "אני", "את", "העצלנין", "שאין", "יוצאין", "מבתיהן", "ברגל", "דכתיב", "(דברים", "יד,", "כו)", "ושמחת", "אתה", "וביתך"]
def paragraph9 : List String := ["איני", "והאמר", "ר'", "יצחק", "מניין", "שחייב", "אדם", "להקביל", "פני", "רבו", "ברגל", "שנא'", "(מלכים", "ב", "ד,", "כג)", "מדוע", "את", "הולכת", "אליו", "היום", "לא", "חדש", "ולא", "שבת", "מכלל", "דבחדש", "ושבת", "מיחייב", "איניש", "לאקבולי", "אפי", "רביה", "לא", "קשיא", "הא", "דאזיל", "ואתי", "ביומיה", "הא", "דאזיל", "ולא", "אתי", "ביומיה"]

def words : List String := paragraph8 ++ paragraph9
abbrev home (visits returnsToday : Bool) := !visits || returnsToday
abbrev reconciled (visits returnsToday : Bool) := visits && home visits returnsToday

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 2).take 2 = ["בר'", "אלעאי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 2 = ["ר'", "אליעזר"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 39).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 1).take 11 = ["מעשה", "בר'", "אלעאי", "שהלך", "להקביל", "פני", "ר'", "אליעזר", "רבו", "בלוד", "ברגל"] ∧
     (words.drop 34).take 3 = ["ושמחת", "אתה", "וביתך"]) ∧
    (home true r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (v r : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 38).take 10 = ["והאמר", "ר'", "יצחק", "מניין", "שחייב", "אדם", "להקביל", "פני", "רבו", "ברגל"] ∧
     (words.drop 72).take 9 = ["הא", "דאזיל", "ואתי", "ביומיה", "הא", "דאזיל", "ולא", "אתי", "ביומיה"]) ∧
    (reconciled v r = true ↔ v = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

end Talmud.VisitingTheTeacherAndReturningHome
