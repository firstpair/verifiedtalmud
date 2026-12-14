import VerifiedTalmud.Catalog
/-! 16b:19–20. The flag records a change from one’s own craft or the craft of one’s ancestors. Code tribes as numbers. Both are placed in Dan by the cited words. -/
namespace Talmud.HiramCraftLineage
open Catalog

def paragraph19 : List String := ["אמר", "ר'", "יוחנן", "מנין", "שלא", "ישנה", "אדם", "מאומנותו", "ומאומנות", "אבותיו", "שנאמר", "(מלכים", "א", "ז,", "יג)", "וישלח", "המלך", "שלמה", "ויקח", "את", "חירם", "מצר", "בן", "אשה", "אלמנה", "הוא", "ממטה", "נפתלי", "ואביו", "איש", "צרי", "חרש", "נחושת"]
def paragraph20 : List String := ["ואמר", "מר", "אימיה", "מבית", "דן", "וכתיב", "{שמות", "ל״א:ו׳}", "אתו", "[את]", "אהליאב", "בן", "אחיסמך", "למטה", "דן"]

def words : List String := paragraph19 ++ paragraph20
abbrev keeps (changes : Bool) := !changes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «king-solomon» then decide ((words.drop 17).take 1 = ["שלמה"]) else
  if p = «hiram» then decide ((words.drop 20).take 1 = ["חירם"]) else
  if p = «oholiav» then decide ((words.drop 43).take 1 = ["אהליאב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «hiram» = true ∧
     inPassage «oholiav» = true ∧
     (words.drop 4).take 6 = ["שלא", "ישנה", "אדם", "מאומנותו", "ומאומנות", "אבותיו"]) ∧
    (keeps c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m o d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «hiram» = true ∧
     inPassage «oholiav» = true ∧
     (words.drop 35).take 3 = ["אימיה", "מבית", "דן"] ∧
     (words.drop 46).take 2 = ["למטה", "דן"]) ∧
    (m = d → o = d → m = o) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HiramCraftLineage
