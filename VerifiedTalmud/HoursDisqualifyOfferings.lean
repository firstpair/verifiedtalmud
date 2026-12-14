import VerifiedTalmud.Catalog
/-! 39b:5–6. Ages are counted in hours and the limit is the end of the first year. Rava infers that hours disqualify offerings: the year can run out between the two rites only if time passes. Count crushed, bruised, torn and cut as one each. -/
namespace Talmud.HoursDisqualifyOfferings
open Catalog

def paragraph5 : List String := ["ומי", "איכא", "מידי", "דבשעת", "שחיטה", "הוי", "בן", "שנה", "ובשעת", "קבלה", "והולכה", "הוי", "בן", "שתי", "שנים", "אמר", "רבא", "זאת", "אומרת", "שעות", "פוסלות", "בקדשים"]
def paragraph6 : List String := ["לימא", "כתנאי", "(ויקרא", "כב,", "כד)", "ומעוך", "וכתות", "ונתוק", "וכרות", "כולן", "בביצים", "דברי", "רבי", "יהודה"]

def words : List String := paragraph5 ++ paragraph6
abbrev inFirstYear (age limit : Nat) : Prop := age ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 4 = ["אמר", "רבא", "זאת", "אומרת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem textualCase (a l h : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 3 = ["שעות", "פוסלות", "בקדשים"]) ∧
    (inFirstYear a l → ¬ inFirstYear (a + h) l → 0 < h) := by
  refine ⟨by decide, ?_⟩
  unfold inFirstYear
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 6 = ["ומעוך", "וכתות", "ונתוק", "וכרות", "כולן", "בביצים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HoursDisqualifyOfferings
