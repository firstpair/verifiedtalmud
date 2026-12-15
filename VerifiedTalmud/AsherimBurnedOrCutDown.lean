import VerifiedTalmud.Catalog
/-! 45b:8–9. The verse on burning asherim speaks of trees planted for idolatry. The first flag marks such a tree, the second a tree worshipped after planting. It is left free for a tree that was planted and only later worshipped, which is also forbidden. -/
namespace Talmud.AsherimBurnedOrCutDown
open Catalog

def paragraph8 : List String := ["והא", "ואשריהם", "תשרפון", "באש", "קא", "נסיב", "לה", "תלמודא"]
def paragraph9 : List String := ["אילו", "לא", "נאמר", "קאמר", "אילו", "לא", "נאמר", "תשרפון", "באש", "הייתי", "אומר", "אשריהם", "תגדעון", "באילן", "שנטעו", "מתחילה", "לכך", "השתא", "דכתיב", "ואשריהם", "תשרפון", "באש", "אייתר", "ליה", "ואשריהם", "תגדעון", "לאילן", "שנטעו", "ולבסוף", "עבדו"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbiddenTree (plantedForIdol worshippedLater : Bool) : Bool := plantedForIdol || worshippedLater

theorem textualCase (w : Bool) :
    ((words.drop 0).take 8 = ["והא", "ואשריהם", "תשרפון", "באש", "קא", "נסיב", "לה", "תלמודא"]) ∧
    (forbiddenTree true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    ((words.drop 30).take 8 = ["אייתר", "ליה", "ואשריהם", "תגדעון", "לאילן", "שנטעו", "ולבסוף", "עבדו"]) ∧
    (forbiddenTree false true = true ∧ forbiddenTree false false = false ∧ forbiddenTree p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AsherimBurnedOrCutDown
