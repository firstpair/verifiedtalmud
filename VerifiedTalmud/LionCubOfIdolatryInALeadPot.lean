import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 64a:6–7. When a hair fell from the fiery lion cub its cry was heard for four hundred parasangs. The first flag says it was thrown into a lead pot, the second that the pot was covered with lead. Lead absorbs sound, so both were needed. -/
namespace Talmud.LionCubOfIdolatryInALeadPot
open Catalog

def paragraph6 : List String := ["נפק", "כגוריא", "דנורא", "מבית", "קדשי", "הקדשים", "אמר", "להו", "נביא", "לישראל", "היינו", "יצרא", "דע\"ז", "בהדי", "דקתפסי", "ליה", "אישתמיט", "ביניתא", "מיניה", "ואזל", "קליה", "בארבע", "מאה", "פרסי", "אמרו", "היכי", "ניעבד", "דילמא", "משמיא", "מרחמי", "עליה"]
def paragraph7 : List String := ["א\"ל", "נביא", "שדיוהו", "בדודא", "דאברא", "וכסיוה", "באברא", "דשייף", "קליה", "דכתיב", "(זכריה", "ה,", "ח)", "ויאמר", "זאת", "הרשעה", "וישלך", "אותה", "אל", "תוך", "האיפה", "וישלך", "את", "האבן", "העופרת", "אל", "פיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev heard (parasangs : Nat) : Bool := decide (parasangs ≤ 400)
abbrev silenced (leadPot leadLid : Bool) : Bool := leadPot && leadLid


def participant (p : Person) : Bool :=
  if p = «zechariah» then decide ((paragraph7.drop 10).take 1 = ["(זכריה"]) else
  false

theorem textualCase  :
    (participant «zechariah» = true) ∧
    (((words.drop 19).take 5 = ["ואזל", "קליה", "בארבע", "מאה", "פרסי"]) ∧
    (heard 400 = true ∧ heard 401 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (participant «zechariah» = true) ∧
    (((words.drop 33).take 5 = ["שדיוהו", "בדודא", "דאברא", "וכסיוה", "באברא"]) ∧
    (silenced true c = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LionCubOfIdolatryInALeadPot
