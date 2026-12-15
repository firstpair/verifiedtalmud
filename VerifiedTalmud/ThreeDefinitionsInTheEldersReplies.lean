import VerifiedTalmud.Catalog
/-! 32a:7. Extract the descriptions following each question. Wisdom concerns foresight and strength concerns self-command. The last answer identifies contentment with one’s portion. Check all three descriptions are distinct. -/
namespace Talmud.ThreeDefinitionsInTheEldersReplies
open Catalog

def words : List String := ["אמר", "להם", "אידין", "מתקרי", "חכים", "אמרו", "ליה", "איזהו", "חכם", "הרואה", "את", "הנולד", "אמר", "להם", "אידין", "מתקרי", "גבור", "אמרו", "לו", "איזהו", "גבור", "הכובש", "את", "יצרו", "אמר", "להן", "אידין", "מתקרי", "עשיר", "אמרו", "ליה", "איזהו", "עשיר", "השמח", "בחלקו"]

abbrev reply (n : Nat) := (words.drop (12*n + 7)).take 5
abbrev answer (n : Nat) := (reply n).drop 2

theorem textualCase  :
    ((words.drop 7).take 5 = ["איזהו", "חכם", "הרואה", "את", "הנולד"] ∧
     (words.drop 19).take 5 = ["איזהו", "גבור", "הכובש", "את", "יצרו"]) ∧
    (answer 0 = ["הרואה","את","הנולד"] ∧ answer 1 = ["הכובש","את","יצרו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 4 = ["איזהו", "עשיר", "השמח", "בחלקו"]) ∧
    (answer 2 = ["השמח","בחלקו"] ∧ [answer 0,answer 1,answer 2].Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeDefinitionsInTheEldersReplies
