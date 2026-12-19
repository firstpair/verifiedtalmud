import VerifiedTalmud.Catalog
/-! 61a:5–8. Treat gleaning as noninterference, communal relief as shared care, and greeting as ordinary civility. Encouragement here concerns work during the seventh year. Compare lending the listed utensils with joining in preparation. In the second household the permission for joint work ends when water is added. -/
namespace Talmud.PeaceAndParticipationInFoodPreparation
open Catalog

def paragraph5 : List String := ["אין", "ממחין", "ביד", "עניי", "נכרים", "בלקט", "בשכחה", "ובפאה", "מפני", "דרכי", "שלום:", "ת\"ר", "מפרנסים", "עניי", "נכרים", "עם", "עניי", "ישראל", "ומבקרין", "חולי", "נכרים", "עם", "חולי", "ישראל", "וקוברין", "מתי", "נכרים", "עם", "מתי", "ישראל", "מפני", "דרכי", "שלום:"]
def paragraph6 : List String := ["מתני׳", "משאלת", "אשה", "לחבירתה", "החשודה", "על", "השביעית", "נפה", "וכברה", "וריחים", "ותנור", "אבל", "לא", "תבור", "ולא", "תטחן", "עמה"]
def paragraph7 : List String := ["אשת", "חבר", "משאלת", "לאשת", "עם", "הארץ", "נפה", "וכברה", "ובוררת", "וטוחנת", "ומרקדת", "עמה", "אבל", "משתטיל", "את", "המים", "לא", "תגע", "עמה", "לפי", "שאין", "מחזיקין", "ידי", "עוברי", "עבירה", "וכולן", "לא", "אמרו", "אלא", "מפני", "דרכי", "שלום"]
def paragraph8 : List String := ["ומחזיקין", "ידי", "נכרים", "בשביעית", "אבל", "לא", "ידי", "ישראל", "ושואלין", "בשלומן", "מפני", "דרכי", "שלום:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
inductive Aid where
  | glean | sustain | visit | bury | greet | encourage
  deriving DecidableEq
def extendAid (a : Aid) (gentile : Bool) := a != .encourage || gentile
def permitted (suspected lending wet : Bool) := lending || (!suspected && !wet)

theorem textualCase (a : Aid) :
    ((words.drop 0).take 8 = ["אין", "ממחין", "ביד", "עניי", "נכרים", "בלקט", "בשכחה", "ובפאה"] ∧
     (words.drop 12).take 18 = ["מפרנסים", "עניי", "נכרים", "עם", "עניי", "ישראל", "ומבקרין", "חולי", "נכרים", "עם", "חולי", "ישראל", "וקוברין", "מתי", "נכרים", "עם", "מתי", "ישראל"] ∧
     (words.drop 82).take 10 = ["ומחזיקין", "ידי", "נכרים", "בשביעית", "אבל", "לא", "ידי", "ישראל", "ושואלין", "בשלומן"]) ∧
    (extendAid a true ≠ extendAid a false ↔ a = .encourage) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (loan wet : Bool) :
    ((words.drop 34).take 6 = ["משאלת", "אשה", "לחבירתה", "החשודה", "על", "השביעית"] ∧
     (words.drop 44).take 6 = ["אבל", "לא", "תבור", "ולא", "תטחן", "עמה"] ∧
     (words.drop 58).take 11 = ["ובוררת", "וטוחנת", "ומרקדת", "עמה", "אבל", "משתטיל", "את", "המים", "לא", "תגע", "עמה"]) ∧
    (permitted true loan wet ≠ permitted false loan wet ↔ loan = false ∧ wet = false) := by
  refine ⟨by decide, ?_⟩
  cases loan <;> cases wet <;> decide

end Talmud.PeaceAndParticipationInFoodPreparation
