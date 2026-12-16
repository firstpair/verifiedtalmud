import VerifiedTalmud.Catalog
/-! 16a:5. The same four words from Psalms appear in the personal example and in the school’s concluding statement. The intervening teaching of the school of Shammai directs preparation for Shabbat from the first day of the week. The school names identify collective teachings. -/
namespace Talmud.HillelsDailyBlessingAndTheTwoSchools
open Catalog

def words : List String := ["אבל", "הלל", "הזקן", "מדה", "אחרת", "היתה", "לו", "שכל", "מעשיו", "לשם", "שמים", "שנאמר", "(תהלים", "סח,", "כ)", "ברוך", "ה'", "יום", "יום", "תניא", "נמי", "הכי", "בית", "שמאי", "אומרים", "מחד", "שביך", "לשבתיך", "ובית", "הלל", "אומרים", "ברוך", "ה'", "יום", "יום"]

abbrev verse160 := (words.drop 15).take 4
abbrev end160 := words.drop (words.length - 4)

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 1).take 2 = ["הלל", "הזקן"]) else
  false

theorem textualCase  :
    (inPassage «hillel» = true ∧
     (words.drop 0).take 7 = ["אבל", "הלל", "הזקן", "מדה", "אחרת", "היתה", "לו"] ∧
     (words.drop 15).take 4 = ["ברוך", "ה'", "יום", "יום"] ∧
     (words.drop 28).take 7 = ["ובית", "הלל", "אומרים", "ברוך", "ה'", "יום", "יום"]) ∧
    (verse160 = ["ברוך","ה'","יום","יום"] ∧ verse160 = end160) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hillel» = true ∧
     (words.drop 22).take 9 = ["בית", "שמאי", "אומרים", "מחד", "שביך", "לשבתיך", "ובית", "הלל", "אומרים"]) ∧
    ((words.drop 25).take 3 = ["מחד","שביך","לשבתיך"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HillelsDailyBlessingAndTheTwoSchools
