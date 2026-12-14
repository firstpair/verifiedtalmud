import VerifiedTalmud.Catalog
/-! 83b:5–7. He was to enter the tavern at the fourth hour and look for a man dozing with a cup in his hand. The flags mark such dozing and the three excuses that follow. A dozing Torah scholar rose early to study, a day laborer rose early for work, a night worker worked through the night; anyone else is a thief. -/
namespace Talmud.DozingDrinkerAtTheTavern
open Catalog

def paragraph5 : List String := ["ר'", "אלעזר", "ב\"ר", "שמעון", "אשכח", "לההוא", "פרהגונא", "דקא", "תפיס", "גנבי", "אמר", "ליה", "היכי", "יכלת", "להו", "לאו", "כחיותא", "מתילי", "דכתיב", "בו", "תרמוש", "כל", "חיתו", "יער", "איכא", "דאמרי", "מהאי", "קרא", "קאמר", "ליה", "(תהלים", "י,", "ט)", "יארב", "במסתר", "כאריה", "בסוכו", "דלמא", "שקלת", "צדיקי", "ושבקת", "רשיעי"]
def paragraph6 : List String := ["א\"ל", "ומאי", "אעביד", "הרמנא", "דמלכא", "הוא", "אמר", "תא", "אגמרך", "היכי", "תעביד", "עול", "בארבע", "שעי", "לחנותא", "כי", "חזית", "איניש", "דקא", "שתי", "חמרא", "וקא", "נקיט", "כסא", "בידיה", "וקא", "מנמנם", "שאול", "עילויה"]
def paragraph7 : List String := ["אי", "צורבא", "מרבנן", "הוא", "וניים", "אקדומי", "קדים", "לגרסיה", "אי", "פועל", "הוא", "קדים", "קא", "עביד", "עבידתיה", "ואי", "עבידתיה", "בליליא", "רדודי", "רדיד", "ואי", "לא", "גנבא", "הוא", "ותפסיה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev arrest (dozing scholar laborer nightWork : Bool) := dozing && !scholar && !laborer && !nightWork

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 1).take 3 = ["אלעזר", "ב\"ר", "שמעון"]) else
  false

theorem textualCase (s l n : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 53).take 4 = ["עול", "בארבע", "שעי", "לחנותא"]) ∧
    (arrest false s l n = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 71).take 8 = ["אי", "צורבא", "מרבנן", "הוא", "וניים", "אקדומי", "קדים", "לגרסיה"]) ∧
    (arrest true true false false = false ∧ arrest true false true false = false ∧ arrest true false false true = false ∧ arrest true false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DozingDrinkerAtTheTavern
