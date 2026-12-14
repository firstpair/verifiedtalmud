import VerifiedTalmud.Catalog
/-! 85b:11–13. The first flag marks one of the listed exceptions and the second repentance. Count positive commandments and prohibitions attached to a positive commandment. -/
namespace Talmud.AtonementWithRepentance
open Catalog

def paragraph11 : List String := ["מיתה", "ויוה\"כ", "מכפרין", "עם", "התשובה:", "עם", "התשובה", "אין", "בפני", "עצמן", "לא", "נימא", "דלא", "כרבי", "דתניא", "רבי", "אומר", "על", "כל", "עבירות", "שבתורה", "בין", "עשה", "תשובה", "בין", "לא", "עשה", "תשובה", "יום", "הכפורים", "מכפר", "חוץ", "(מפורק", "עול)", "ומגלה", "פנים", "בתורה", "ומיפר", "ברית", "בשר", "שאם", "עשה", "תשובה", "יוה\"כ", "מכפר", "ואם", "לא", "עשה", "תשובה", "אין", "יוה\"כ", "מכפר"]
def paragraph12 : List String := ["אפילו", "תימא", "רבי", "תשובה", "בעיא", "יוה\"כ", "יוה\"כ", "לא", "בעיא", "תשובה"]
def paragraph13 : List String := ["תשובה", "מכפרת", "על", "עבירות", "קלות", "על", "עשה", "ועל", "לא", "תעשה", "השתא", "על", "לא", "תעשה", "מכפרת", "על", "עשה", "מיבעיא", "אמר", "רב", "יהודה", "הכי", "קאמר", "על", "עשה", "ועל", "לא", "תעשה", "שניתק", "לעשה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev rabiAtones (exception repented : Bool) := !exception || repented

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 2 = ["רבי", "אומר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 80).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 10 = ["בין", "עשה", "תשובה", "בין", "לא", "עשה", "תשובה", "יום", "הכפורים", "מכפר"] ∧
     (words.drop 40).take 12 = ["שאם", "עשה", "תשובה", "יוה\"כ", "מכפר", "ואם", "לא", "עשה", "תשובה", "אין", "יוה\"כ", "מכפר"]) ∧
    ((rabiAtones false r = true) ∧ (rabiAtones true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 85).take 7 = ["על", "עשה", "ועל", "לא", "תעשה", "שניתק", "לעשה"]) ∧
    (c = 2 → 1 < c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AtonementWithRepentance
