import VerifiedTalmud.Catalog
/-! 102a:4–6. Her brother-in-law was king, her husband High Priest, her son deputy, her grandson anointed for war and her brother prince of a tribe. Every anger in the Torah has a recorded mark; here anger is stated and no mark is. -/
namespace Talmud.ElishevasFiveJoys
open Catalog

def paragraph4 : List String := ["מיתיבי", "חמש", "שמחות", "היתה", "אלישבע", "יתירה", "על", "בנות", "ישראל", "יבמה", "מלך", "אישה", "כהן", "גדול", "בנה", "סגן", "בן", "בנה", "משוח", "מלחמה", "ואחיה", "נשיא", "שבט", "ואבילה", "על", "שני", "בניה"]
def paragraph5 : List String := ["קתני", "מיהת", "יבמה", "מלך", "מלך", "אין", "כ\"ג", "לא", "אימא", "אף", "מלך"]
def paragraph6 : List String := ["כתנאי", "(שמות", "ד,", "יד)", "ויחר", "אף", "ה'", "במשה", "רבי", "יהושע", "בן", "קרחה", "אומר", "כל", "חרון", "אף", "שבתורה", "נאמר", "בו", "רושם", "וזה", "לא", "נאמר", "בו", "רושם"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev noMarkRecorded (angerStated markStated : Bool) := angerStated && !markStated

def inPassage (p : Person) : Bool :=
  if p = «elisheva» then decide ((words.drop 4).take 1 = ["אלישבע"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 47).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «moses» then decide ((words.drop 45).take 1 = ["במשה"]) else
  false

theorem textualCase (king priest deputy anointed prince : Nat) :
    (inPassage «elisheva» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 1).take 8 = ["חמש", "שמחות", "היתה", "אלישבע", "יתירה", "על", "בנות", "ישראל"]) ∧
    (king = 1 → priest = 1 → deputy = 1 → anointed = 1 → prince = 1 → king + priest + deputy + anointed + prince = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a m : Bool) :
    (inPassage «elisheva» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 51).take 12 = ["כל", "חרון", "אף", "שבתורה", "נאמר", "בו", "רושם", "וזה", "לא", "נאמר", "בו", "רושם"]) ∧
    (noMarkRecorded a m = true ↔ a = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.ElishevasFiveJoys
