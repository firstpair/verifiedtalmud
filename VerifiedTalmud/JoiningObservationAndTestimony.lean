import VerifiedTalmud.Catalog
/-! 30b:1. Both positions in this explanation adopt the Rabbis’ requirement of joint observation. Their disagreement concerns extending it to testimony. Assume the only remaining question is whether the witnesses’ appearances in court must also be simultaneous. -/
namespace Talmud.JoiningObservationAndTestimony
open Catalog

def words : List String := ["ודכולי", "עלמא", "כרבנן", "דפליגי", "עליה", "דרבי", "יהושע", "בן", "קרחה", "והכא", "באקושי", "הגדה", "לראיה", "קא", "מיפלגי", "מר", "סבר", "מקשינן", "הגדה", "לראיה", "ומר", "סבר", "לא", "מקשינן"]

abbrev accepts (analogize sawTogether testifiedTogether : Bool) := sawTogether && (!analogize || testifiedTogether)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 5).take 4 = ["דרבי", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 0).take 9 = ["ודכולי", "עלמא", "כרבנן", "דפליגי", "עליה", "דרבי", "יהושע", "בן", "קרחה"] ∧
     (words.drop 10).take 5 = ["באקושי", "הגדה", "לראיה", "קא", "מיפלגי"]) ∧
    (accepts a false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 15).take 9 = ["מר", "סבר", "מקשינן", "הגדה", "לראיה", "ומר", "סבר", "לא", "מקשינן"]) ∧
    (accepts true s t ≠ accepts false s t ↔ s = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.JoiningObservationAndTestimony
