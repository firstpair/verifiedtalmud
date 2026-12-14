import VerifiedTalmud.Catalog
/-! 60b:11–12. The flag records whether her face turned pale. The report is given by Rav Huna bar Bizna in the name of Rabbi Shimon Ḥasida. Assume each was tested once and all four hundred were found to be virgins, as the verse reports. -/
namespace Talmud.FrontletAndCaskTests
open Catalog

def paragraph11 : List String := ["מנא", "ידעי", "אמר", "רב", "הונא", "בר", "ביזנא", "אמר", "ר'", "שמעון", "חסידא", "העבירום", "לפני", "הציץ", "כל", "שפניה", "מוריקות", "בידוע", "שהיא", "ראויה", "ליבעל", "כל", "שאין", "פניה", "מוריקות", "בידוע", "שאינה", "ראויה", "ליבעל", "אמר", "רב", "נחמן", "סימן", "לעבירה", "הדרוקן"]
def paragraph12 : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(שופטים", "כא,", "יב)", "וימצאו", "מיושבי", "יבש", "גלעד", "ארבע", "מאות", "נערה", "בתולה", "אשר", "לא", "ידעו", "איש", "למשכב", "זכר", "מנא", "ידעי", "אמר", "רב", "כהנא", "הושיבום", "על", "פי", "חבית", "של", "יין", "בעולה", "ריחה", "נודף", "בתולה", "אין", "ריחה", "נודף"]

def words : List String := paragraph11 ++ paragraph12
abbrev fit (pale : Bool) := pale

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 14).take 7 = ["כל", "שפניה", "מוריקות", "בידוע", "שהיא", "ראויה", "ליבעל"] ∧
     (words.drop 21).take 8 = ["כל", "שאין", "פניה", "מוריקות", "בידוע", "שאינה", "ראויה", "ליבעל"]) ∧
    (fit a ≠ fit b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n a b : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 46).take 4 = ["ארבע", "מאות", "נערה", "בתולה"] ∧
     (words.drop 67).take 7 = ["בעולה", "ריחה", "נודף", "בתולה", "אין", "ריחה", "נודף"]) ∧
    (n = 400 → a + b = n → a = n → b = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FrontletAndCaskTests
