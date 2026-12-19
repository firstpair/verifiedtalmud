import VerifiedTalmud.Catalog
/-! 39a:1–2. The flag says whether base blood. No. -/
namespace Talmud.BaseBloodsNeedWashing
open Catalog

def paragraph1 : List String := ["והתניא", "דמים", "הטעונין", "יסוד", "טעונין", "כיבוס", "ומחשבה", "מועלת", "בהן", "והמעלה", "מהן", "בחוץ", "חייב"]
def paragraph2 : List String := ["ודמים", "הנשפכין", "לאמה", "אין", "טעונין", "כיבוס", "ואין", "מחשבה", "מועלת", "בהן", "והמעלה", "מהן", "בחוץ", "פטור"]

def words : List String := paragraph1 ++ paragraph2
abbrev wash5489 (base : Bool) : Bool := base

theorem textualCase  :
    ((words.drop 1).take 5 = ["דמים", "הטעונין", "יסוד", "טעונין", "כיבוס"]) ∧
    (wash5489 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["ודמים", "הנשפכין", "לאמה", "אין", "טעונין", "כיבוס"]) ∧
    (wash5489 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BaseBloodsNeedWashing
