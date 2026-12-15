import VerifiedTalmud.Catalog
/-! 109a:15–16. The flags mark an idolatrous act and that the act is a Temple service. Rav Yehuda: slaughter is not a service, so the priest’s offering is still a pleasing aroma. With the same flags: “because they served them” and “they shall not come near to serve as priests” disqualify only one who performed a service, and slaughter is not one. -/
namespace Talmud.PriestWhoSlaughteredForIdolatry
open Catalog

def paragraph15 : List String := ["גמ׳", "אמר", "רב", "יהודה", "כהן", "ששחט", "לעבודת", "כוכבים", "קרבנו", "ריח", "ניחוח"]
def paragraph16 : List String := ["אמר", "רב", "יצחק", "בר", "אבדימי", "מאי", "קראה", "(יחזקאל", "מד,", "יב)", "יען", "אשר", "ישרתו", "אותם", "לפני", "גילוליהם", "והיו", "לבית", "ישראל", "למכשול", "עון", "על", "כן", "נשאתי", "ידי", "עליהם", "נאום", "ה'", "אלהים", "ונשאו", "עונם", "וכתיב", "בתריה", "ולא", "יגשו", "אלי", "לכהן", "לי", "אי", "עבד", "שירות", "אין", "שחיטה", "לאו", "שירות", "הוא:"]

def words : List String := paragraph15 ++ paragraph16
abbrev disqualified (idolatrousAct isService : Bool) := idolatrousAct && isService

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 12).take 4 = ["רב", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 4).take 7 = ["כהן", "ששחט", "לעבודת", "כוכבים", "קרבנו", "ריח", "ניחוח"]) ∧
    (disqualified true false = false ∧ disqualified false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 49).take 6 = ["אי", "עבד", "שירות", "אין", "שחיטה", "לאו"]) ∧
    (disqualified true true = true ∧ disqualified i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PriestWhoSlaughteredForIdolatry
