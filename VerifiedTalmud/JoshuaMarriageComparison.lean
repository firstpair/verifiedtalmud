import VerifiedTalmud.Catalog
/-! 45a:15. Given another willing family, the present refusal does not eliminate all prospects. The reply contrasts the actual suitor with the hypothetical example by the availability of alternatives. -/
namespace Talmud.JoshuaMarriageComparison
open Catalog

def words : List String := ["א\"ל", "אי", "ניהוי", "כיהושע", "בן", "נון", "לא", "יהיבנא", "ליה", "ברתי", "א\"ל", "אי", "הוה", "כיהושע", "בן", "נון", "אי", "מר", "לא", "יהיב", "ליה", "אחריני", "יהבי", "ליה", "האי", "אי", "מר", "לא", "יהיב", "ליה", "אחריני", "לא", "יהבי", "ליה"]

abbrev prospect (here elsewhere : Bool) := here || elsewhere

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 3).take 1 = ["כיהושע"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 3).take 3 = ["כיהושע", "בן", "נון"] ∧
     (words.drop 16).take 8 = ["אי", "מר", "לא", "יהיב", "ליה", "אחריני", "יהבי", "ליה"]) ∧
    (prospect h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 24).take 10 = ["האי", "אי", "מר", "לא", "יהיב", "ליה", "אחריני", "לא", "יהבי", "ליה"]) ∧
    (prospect true e ≠ prospect false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.JoshuaMarriageComparison
