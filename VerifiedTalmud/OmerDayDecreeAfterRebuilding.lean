import VerifiedTalmud.Catalog
/-! 30a:21–24. By then dawn had already permitted the new grain, since no Temple stood at dawn; the flags mark a standing Temple, the omer offered and dawn passed. A Temple rebuilt near sunset on the fifteenth, or at night: at dawn the Temple stands, so only the omer permits, and people used to eating at dawn would err. -/
namespace Talmud.OmerDayDecreeAfterRebuilding
open Catalog

def paragraph21 : List String := ["דמיבני", "אימת", "אילימא", "דאיבני", "בשיתסר", "הרי", "האיר", "מזרח", "התיר"]
def paragraph22 : List String := ["אלא", "דאיבני", "בחמיסר", "מחצות", "היום", "ולהלן", "לשתרי", "דהא", "תנן", "הרחוקין", "מותרין", "מחצות", "היום", "ולהלן", "לפי", "שאין", "ב\"ד", "מתעצלים", "בו"]
def paragraph23 : List String := ["לא", "נצרכא", "דאיבני", "בחמיסר", "סמוך", "לשקיעת", "החמה", "אי", "נמי", "דאיבני", "בליליא"]
def paragraph24 : List String := ["(אמר)", "רב", "נחמן", "בר", "יצחק", "רבן", "יוחנן", "בן", "זכאי"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev newGrainAllowed (templeStands omerOffered dawnPassed : Bool) : Bool := if templeStands then omerOffered else dawnPassed

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 40).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 44).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 2).take 7 = ["אילימא", "דאיבני", "בשיתסר", "הרי", "האיר", "מזרח", "התיר"]) ∧
    (newGrainAllowed false o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 28).take 7 = ["לא", "נצרכא", "דאיבני", "בחמיסר", "סמוך", "לשקיעת", "החמה"]) ∧
    (newGrainAllowed true false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OmerDayDecreeAfterRebuilding
