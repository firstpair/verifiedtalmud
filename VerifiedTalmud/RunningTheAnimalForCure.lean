import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 53b:11–12. The first tanna forbids it and Rabbi Oshaya permits. Rava taught that the halakha follows Rabbi Oshaya. One teaching forbids going out with the pouch and the other permits. The flags code the two rulings. -/
namespace Talmud.RunningTheAnimalForCure
open Catalog

def paragraph11 : List String := ["ר\"נ", "בר", "יצחק", "אמר", "שחיקת", "סממנין", "גופה", "תנאי", "היא", "דתני'", "בהמה", "שאכלה", "כרשינין", "לא", "יריצנה", "בחצר", "בשביל", "שתתרפה", "ורבי", "אושעיא", "מתיר", "דרש", "רבא", "הלכה", "כרבי", "אושעיא:"]
def paragraph12 : List String := ["אמר", "מר", "לא", "יצא", "הזב", "בכיס", "שלו", "ולא", "עזים", "בכיס", "שבדדיהן", "והתניא", "יוצאות", "עזים", "בכיס", "שבדדיהן"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayRun (oshayaView : Bool) := oshayaView
abbrev conflict (first second : Bool) := first != second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 18).take 3 = ["ורבי", "אושעיא", "מתיר"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["דרש", "רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((paragraph11.drop 0).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (v : Bool) :
    (participant «rav-nahman-b-yitzhak» = true) ∧
    ((inPassage «rabbi-oshaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["לא", "יריצנה", "בחצר", "בשביל", "שתתרפה"]) ∧
    (mayRun v = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a : Bool) :
    (participant «rav-nahman-b-yitzhak» = true) ∧
    ((inPassage «rabbi-oshaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 4 = ["יוצאות", "עזים", "בכיס", "שבדדיהן"]) ∧
    (conflict a (!a) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RunningTheAnimalForCure
