import VerifiedTalmud.Catalog
/-! 19b:9. The first flag marks a verse that writes awareness explicitly, the second that awareness is only derived from “and it was hidden”. With Temple impurity awareness is not written explicitly, so full awareness is not required. The flags are as before. Elsewhere it is written “if his sin be known to him” (Leviticus 4:23); with the explicit verse and nothing merely derived from concealment, full awareness is required, which reconciles Rabbi Yoḥanan’s two statements. -/
namespace Talmud.RabbiYochananOnTwoKindsOfAwareness
open Catalog

def words : List String := ["בשלמא", "דרבי", "יוחנן", "אדרבי", "יוחנן", "לא", "קשיא", "כאן", "עשו", "ולא", "בכל", "התורה", "כולה", "עשו", "הכא", "הוא", "דלא", "כתיבא", "ידיעה", "בהדיא", "מונעלם", "הוא", "דקא", "אתי", "ולא", "בכל", "התורה", "כולה", "עשו", "דכתיב", "(ויקרא", "ד,", "כג)", "או", "הודע", "אליו", "ידיעה", "מעלייתא", "בעינן"]

abbrev fullAwarenessRequired (explicitVerse derivedFromHidden : Bool) : Bool := explicitVerse && !derivedFromHidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 6 = ["הכא", "הוא", "דלא", "כתיבא", "ידיעה", "בהדיא"]) ∧
    (fullAwarenessRequired false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 3 = ["ידיעה", "מעלייתא", "בעינן"]) ∧
    (fullAwarenessRequired e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RabbiYochananOnTwoKindsOfAwareness
