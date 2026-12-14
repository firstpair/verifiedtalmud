import VerifiedTalmud.Catalog
/-! 63b:5–6. Only if the deed wrote “depth and height.” The first flag marks that wording, the second the sale. When its parapet is ten handbreadths high, it is a separate place. -/
namespace Talmud.ParapetTenHandbreadthsHigh
open Catalog

def paragraph5 : List String := ["והא", "אע\"פ", "שכתב", "לו", "קתני", "הכי", "קאמר", "אע\"פ", "שלא", "כתב", "לו", "כמי", "שכתב", "דמי", "למיקנא", "עומקא", "ורומא", "למיקנא", "בור", "ודות", "ומחילות", "אי", "כתב", "ליה", "עומקא", "ורומא", "קני", "ואי", "לא", "כתב", "לא", "קני"]
def paragraph6 : List String := ["תא", "שמע", "ולא", "את", "הגג", "בזמן", "שיש", "לו", "מעקה", "גבוה", "עשרה", "טפחים"]

def words : List String := paragraph5 ++ paragraph6
abbrev acquiresDepthHeight (wroteDepthHeight soldHouse : Bool) := wroteDepthHeight && soldHouse
abbrev roofSeparate (parapet : Nat) : Prop := 10 ≤ parapet

theorem textualCase (s : Bool) :
    ((words.drop 21).take 11 = ["אי", "כתב", "ליה", "עומקא", "ורומא", "קני", "ואי", "לא", "כתב", "לא", "קני"]) ∧
    (acquiresDepthHeight false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Nat) :
    ((words.drop 34).take 10 = ["ולא", "את", "הגג", "בזמן", "שיש", "לו", "מעקה", "גבוה", "עשרה", "טפחים"]) ∧
    (h = 10 → roofSeparate h) := by
  refine ⟨by decide, ?_⟩
  unfold roofSeparate
  omega

end Talmud.ParapetTenHandbreadthsHigh
