import VerifiedTalmud.Catalog
/-! 61b:5. In Rabbi Meir’s two procedures the same minority screen applies symmetrically. Interchanging which party is a minor leaves the exclusion unchanged. The reply accepts the analogy for ḥalitza. Relative to checking the male alone, the analogy changes the result exactly when only the female is a minor. -/
namespace Talmud.MeirTwoMinorExclusions
open Catalog

def words : List String := ["וכרבי", "מאיר", "מי", "סבר", "לה", "והתניא", "קטן", "וקטנה", "לא", "חולצין", "ולא", "מיבמין", "דברי", "רבי", "מאיר", "אמרו", "לו", "לרבי", "מאיר", "יפה", "אמרת", "שאין", "חולצין", "(דברים", "כה,", "ז)", "איש", "כתיב", "בפרשה", "ומקשינן", "אשה", "לאיש", "אלא", "מאי", "טעמא", "אין", "מיבמין"]

def excluded (boy girl : Bool) := boy || girl

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 13).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 9 = ["קטן", "וקטנה", "לא", "חולצין", "ולא", "מיבמין", "דברי", "רבי", "מאיר"]) ∧
    (excluded m f = excluded f m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 11 = ["איש", "כתיב", "בפרשה", "ומקשינן", "אשה", "לאיש", "אלא", "מאי", "טעמא", "אין", "מיבמין"]) ∧
    (excluded m f ≠ m ↔ m = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.MeirTwoMinorExclusions
