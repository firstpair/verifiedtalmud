import VerifiedTalmud.Catalog
/-! 38a:7–8. Model Rabbi Yonatan’s objection as a proposed restriction, with a High Priest performing communal service. Take a son serving as an ordinary priest on a day other than the new moon. Assume an otherwise qualifying service for the blessing. -/
namespace Talmud.RaisedHandsBeyondTheDedication
open Catalog

def paragraph7 : List String := ["קשיא", "ליה", "לר'", "יונתן", "אי", "מה", "להלן", "כהן", "גדול", "וראש", "חודש", "ועבודת", "צבור", "אף", "כאן", "כהן", "גדול", "וראש", "חודש", "ועבודת", "ציבור"]
def paragraph8 : List String := ["ר'", "נתן", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(דברים", "יח,", "ה)", "הוא", "ובניו", "כל", "הימים", "מקיש", "בניו", "לו", "מה", "הוא", "בנשיאות", "כפים", "אף", "בניו", "בנשיאות", "כפים", "וכתיב", "כל", "הימים", "ואיתקש", "ברכה", "לשירות"]

def words : List String := paragraph7 ++ paragraph8
abbrev narrow (high newMoon communal : Bool) := high && newMoon && communal
abbrev natan (priest service : Bool) := priest && service

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 2).take 2 = ["לר'", "יונתן"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 21).take 2 = ["ר'", "נתן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 13).take 8 = ["אף", "כאן", "כהן", "גדול", "וראש", "חודש", "ועבודת", "ציבור"]) ∧
    (narrow true m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 32).take 4 = ["הוא", "ובניו", "כל", "הימים"] ∧
     (words.drop 43).take 4 = ["אף", "בניו", "בנשיאות", "כפים"]) ∧
    (natan true true = true ∧ narrow false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RaisedHandsBeyondTheDedication
