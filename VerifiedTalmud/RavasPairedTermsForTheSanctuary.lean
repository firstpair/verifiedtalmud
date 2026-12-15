import VerifiedTalmud.Catalog
/-! 82b:9–11. Track explicit coverage of the Sanctuary and innermost chamber respectively in this derivation. Given the second term, the first identifies the additional class. The worker pair records permanent and fixed-term acquisition respectively. -/
namespace Talmud.RavasPairedTermsForTheSanctuary
open Catalog

def paragraph9 : List String := ["תנו", "רבנן", "פנימה", "אין", "לי", "אלא", "פנימה", "היכל", "מנין", "ת\"ל", "(ויקרא", "י,", "יח)", "אל", "הקדש", "פנימה"]
def paragraph10 : List String := ["ויאמר", "קודש", "ואל", "יאמר", "פנימה", "אמר", "רבא", "בא", "זה", "ולימד", "על", "זה", "מידי", "דהוה", "אתושב", "ושכיר"]
def paragraph11 : List String := ["דתניא", "תושב", "זה", "קנוי", "קנין", "עולם", "שכיר", "זה", "קנוי", "קנין", "שנים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev covered (holy withinTerm : Bool) := (holy && withinTerm, withinTerm)
abbrev tenure (tenant hired : Bool) := (tenant && hired, hired)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["פנימה", "אין", "לי", "אלא", "פנימה", "היכל", "מנין"] ∧
     (words.drop 13).take 3 = ["אל", "הקדש", "פנימה"]) ∧
    (covered false true = (false,true) ∧ covered true true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 7 = ["אמר", "רבא", "בא", "זה", "ולימד", "על", "זה"] ∧
     (words.drop 33).take 10 = ["תושב", "זה", "קנוי", "קנין", "עולם", "שכיר", "זה", "קנוי", "קנין", "שנים"]) ∧
    (covered a true = tenure a true ∧ tenure a true = (a,true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavasPairedTermsForTheSanctuary
