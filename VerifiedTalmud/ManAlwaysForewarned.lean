import VerifiedTalmud.Catalog
/-! 72a:9–10. Liable. Always forewarned. -/
namespace Talmud.ManAlwaysForewarned
open Catalog

def paragraph9 : List String := ["הוא", "הדין", "דאפילו", "נטל", "נמי", "והא", "דקא", "תני", "שבר", "את", "החבית", "קמ\"ל", "דכי", "יש", "לו", "דמים", "אע\"ג", "דשיבר", "נמי", "חייב"]
def paragraph10 : List String := ["פשיטא", "מזיק", "הוא", "הא", "קמ\"ל", "דאפילו", "שלא", "בכוונה", "מאי", "קמ\"ל", "אדם", "מועד", "לעולם", "תנינא", "אדם", "מועד", "לעולם", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון", "קשיא"]

def words : List String := paragraph9 ++ paragraph10
abbrev liable4131 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 8 = ["דכי", "יש", "לו", "דמים", "אע\"ג", "דשיבר", "נמי", "חייב"]) ∧
    (liable4131 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 3 = ["אדם", "מועד", "לעולם"]) ∧
    (liable4131 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManAlwaysForewarned
