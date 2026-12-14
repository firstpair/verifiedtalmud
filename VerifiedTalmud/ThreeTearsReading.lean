import VerifiedTalmud.Catalog
/-! 5b:13–14. One tear is assigned to each of three losses. The flag marks Israel’s exile. The Gemara treats exile itself as the neglect of Torah. -/
namespace Talmud.ThreeTearsReading
open Catalog

def paragraph13 : List String := ["(ירמיהו", "יג,", "יז)", "ודמע", "תדמע", "ותרד", "עיני", "דמעה", "כי", "נשבה", "עדר", "ה'", "אמר", "ר'", "אלעזר", "שלש", "דמעות", "הללו", "למה", "אחת", "על", "מקדש", "ראשון", "ואחת", "על", "מקדש", "שני", "ואחת", "על", "ישראל", "שגלו", "ממקומן", "ואיכא", "דאמרי", "אחת", "על", "ביטול", "תורה"]
def paragraph14 : List String := ["בשלמא", "למאן", "דאמר", "על", "ישראל", "שגלו", "היינו", "דכתיב", "כי", "נשבה", "עדר", "ה'", "אלא", "למאן", "דאמר", "על", "ביטול", "תורה", "מאי", "כי", "נשבה", "עדר", "ה'", "כיון", "שגלו", "ישראל", "ממקומן", "אין", "לך", "ביטול", "תורה", "גדול", "מזה"]

def words : List String := paragraph13 ++ paragraph14
abbrev neglect (exiled : Bool) := exiled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 14).take 1 = ["אלעזר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 4 = ["שלש", "דמעות", "הללו", "למה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 61).take 10 = ["כיון", "שגלו", "ישראל", "ממקומן", "אין", "לך", "ביטול", "תורה", "גדול", "מזה"]) ∧
    (neglect e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThreeTearsReading
