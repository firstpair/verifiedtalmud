import VerifiedTalmud.Catalog
/-! 27b:16–18. The reply to the question about Rav Hisda retains the reported attribution. True selects Beit Shammai. In the rejected appraisal reading the supplement would be required only by Beit Hillel. -/
namespace Talmud.AppraisalAndReversingTheSchools
open Catalog

def paragraph16 : List String := ["תניא", "נמי", "הכי", "בית", "שמאי", "אומרים", "מוסיפין", "ובית", "הלל", "אומרים", "אין", "מוסיפין", "היכי", "דמי", "אי", "לא", "נישום", "מאי", "טעמא", "דבית", "שמאי", "אלא", "דנישום"]
def paragraph17 : List String := ["לימא", "רב", "חסדא", "דאמר", "כבית", "שמאי", "לעולם", "דלא", "נישום", "ובית", "שמאי", "מחמירין"]
def paragraph18 : List String := ["אי", "בעית", "אימא", "לעולם", "דנישום", "ואיפוך", "בית", "שמאי", "אומרים", "אין", "מוסיף", "וליתניה", "גבי", "קולי", "ב\"ש", "וחומרי", "בית", "הלל", "אלא", "לעולם", "דלא", "נישום", "וב\"ש", "מחמירין:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev addition (reverseReport shammai : Bool) := xor reverseReport shammai

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 24).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 9 = ["בית", "שמאי", "אומרים", "מוסיפין", "ובית", "הלל", "אומרים", "אין", "מוסיפין"] ∧
     (words.drop 23).take 6 = ["לימא", "רב", "חסדא", "דאמר", "כבית", "שמאי"] ∧
     (words.drop 29).take 6 = ["לעולם", "דלא", "נישום", "ובית", "שמאי", "מחמירין"]) ∧
    (addition false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 38).take 8 = ["לעולם", "דנישום", "ואיפוך", "בית", "שמאי", "אומרים", "אין", "מוסיף"] ∧
     (words.drop 46).take 7 = ["וליתניה", "גבי", "קולי", "ב\"ש", "וחומרי", "בית", "הלל"]) ∧
    (addition true true = false ∧ addition true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppraisalAndReversingTheSchools
