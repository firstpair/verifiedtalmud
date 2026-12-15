import VerifiedTalmud.Catalog
/-! 89a:2. Use the alternative explanation Rava supplies to construct an observationally identical case without the alleged act. Consider two candidate explanations of the report. This tests logical ambiguity and makes no factual determination concerning any person. -/
namespace Talmud.AmbiguousObservationAndTheCityRumor
open Catalog

def words : List String := ["אמר", "רבא", "יצא", "לה", "שם", "מזנה", "בעיר", "אין", "חוששין", "לה", "מ\"ט", "פריצותא", "בעלמא", "הוא", "דחזו", "לה"]

abbrev explainReport (alleged lesser : Bool) := alleged || lesser

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["אמר", "רבא", "יצא", "לה", "שם", "מזנה", "בעיר", "אין", "חוששין", "לה"]) ∧
    (explainReport false true = explainReport true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["פריצותא", "בעלמא", "הוא", "דחזו", "לה"]) ∧
    (explainReport false l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AmbiguousObservationAndTheCityRumor
