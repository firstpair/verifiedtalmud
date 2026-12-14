import VerifiedTalmud.Catalog
/-! 74b:2–3. The first flag is refraining; the second is an action done to cause suffering. Affliction, like labor, is passive. The first flag is the rule that affliction, like labor, admits no distinctions; the second is that he is comfortable where he sits. -/
namespace Talmud.AfflictionBySittingStill
open Catalog

def paragraph2 : List String := ["ת\"ר", "(ויקרא", "טז,", "כט)", "תענו", "את", "נפשותיכם", "יכול", "ישב", "בחמה", "או", "בצנה", "כדי", "שיצטער", "תלמוד", "לומר", "(ויקרא", "טז,", "כט)", "וכל", "מלאכה", "לא", "תעשו", "מה", "מלאכה", "שב", "ואל", "תעשה", "אף", "ענוי", "נפש", "שב", "ואל", "תעשה"]
def paragraph3 : List String := ["ואימא", "היכא", "דיתיב", "בשימשא", "וחיים", "ליה", "לא", "נימא", "ליה", "קום", "תוב", "בטולא", "יתיב", "בטולא", "וקריר", "ליה", "לא", "נימא", "ליה", "קום", "תוב", "בשימשא", "דומיא", "דמלאכה", "מה", "מלאכה", "לא", "חלקת", "בה", "אף", "ענוי", "לא", "תחלוק", "בו"]

def words : List String := paragraph2 ++ paragraph3
abbrev affliction (passive active : Bool) := passive && !active
abbrev toldToMove (passiveRule comfortable : Bool) := !passiveRule && comfortable

theorem textualCase  :
    ((words.drop 23).take 11 = ["מה", "מלאכה", "שב", "ואל", "תעשה", "אף", "ענוי", "נפש", "שב", "ואל", "תעשה"]) ∧
    (affliction true false = true ∧ affliction false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 58).take 10 = ["מה", "מלאכה", "לא", "חלקת", "בה", "אף", "ענוי", "לא", "תחלוק", "בו"]) ∧
    (toldToMove true c = false ∧ toldToMove false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AfflictionBySittingStill
