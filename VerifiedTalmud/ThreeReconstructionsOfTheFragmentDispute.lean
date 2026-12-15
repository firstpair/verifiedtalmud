import VerifiedTalmud.Catalog
/-! 49b:14–16. Index each proposed account by the object over which it locates disagreement. Use the last proposal and take segments to mean those a layperson can reassemble. -/
namespace Talmud.ThreeReconstructionsOfTheFragmentDispute
open Catalog

def paragraph14 : List String := ["לימא", "בהא", "קמיפלגי", "דמ\"ס", "עובדין", "לשברין", "ומ\"ס", "אין", "עובדין", "לשברין"]
def paragraph15 : List String := ["לא", "דכ\"ע", "עובדין", "לשברין", "והכא", "בשברי", "שברים", "קמיפלגי", "מ\"ס", "שברי", "שברים", "אסורין", "ומ\"ס", "שברי", "שברים", "מותרין"]
def paragraph16 : List String := ["ואיבע\"א", "דכ\"ע", "שברי", "שברים", "מותרין", "והכא", "בעבודת", "כוכבי'", "של", "חליות", "ובהדיוט", "שיכול", "להחזירה", "קמיפלגי", "מ\"ס", "כיון", "דהדיוט", "יכול", "להחזירה", "לא", "בטלה", "ומ\"ס", "אין", "עבודת", "כוכבים", "בטלה", "אלא", "דרך", "גדילתה", "דהיינו", "אורחיה", "הא", "לאו", "גדילתה", "היא", "ואין", "צריכה", "לבטל:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
inductive CaseKind where | fragments | smaller | segments deriving DecidableEq
abbrev disputed (reading subject : CaseKind) := reading == subject

theorem textualCase (s : CaseKind) :
    ((words.drop 0).take 3 = ["לימא", "בהא", "קמיפלגי"] ∧
     (words.drop 10).take 8 = ["לא", "דכ\"ע", "עובדין", "לשברין", "והכא", "בשברי", "שברים", "קמיפלגי"]) ∧
    (disputed .fragments s ≠ disputed .smaller s ↔ s ≠ .segments) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 27).take 4 = ["דכ\"ע", "שברי", "שברים", "מותרין"] ∧
     (words.drop 36).take 4 = ["ובהדיוט", "שיכול", "להחזירה", "קמיפלגי"]) ∧
    (disputed .segments .segments = true ∧ disputed .segments .smaller = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeReconstructionsOfTheFragmentDispute
