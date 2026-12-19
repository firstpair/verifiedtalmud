import VerifiedTalmud.Catalog
/-! 70a:1–2. Not end to start. No slander. -/
namespace Talmud.NoSkippingInTorah
open Catalog

def paragraph1 : List String := ["ובלבד", "שלא", "ידלג", "מסוף", "הספר", "לתחילתו"]
def paragraph2 : List String := ["וגולל", "ספר", "תורה", "וכו'", "וכל", "כך", "למה", "כדי", "שלא", "להוציא", "לעז", "על", "ספר", "תורה"]

def words : List String := paragraph1 ++ paragraph2
abbrev slander4806 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["ובלבד", "שלא", "ידלג", "מסוף", "הספר", "לתחילתו"]) ∧
    (slander4806 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["כדי", "שלא", "להוציא", "לעז", "על", "ספר", "תורה"]) ∧
    (slander4806 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoSkippingInTorah
