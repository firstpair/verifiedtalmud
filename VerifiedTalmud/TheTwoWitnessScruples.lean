import VerifiedTalmud.Catalog
/-! 37b:1. Assume the other conditions of the cited law. Either seeing or knowing supplies the premise for the objection to silence. The same introduction leads first to Leviticus on silence and then to Proverbs in response to concern over responsibility. -/
namespace Talmud.TheTwoWitnessScruples
open Catalog

def words : List String := ["מה", "לנו", "ולצרה", "הזאת", "והלא", "כבר", "נאמר", "(ויקרא", "ה,", "א)", "והוא", "עד", "או", "ראה", "או", "ידע", "אם", "לא", "יגיד", "וגו'", "ושמא", "תאמרו", "מה", "לנו", "לחוב", "בדמו", "של", "זה", "והלא", "כבר", "נאמר", "(משלי", "יא,", "י)", "באבוד", "רשעים", "רנה:"]

abbrev silence224 (saw knew spoke : Bool) := (saw || knew) && !spoke
abbrev first224 := (words.drop 4).take 3
abbrev second224 := (words.drop 28).take 3
abbrev reply224 := ["והלא","כבר","נאמר"]

theorem textualCase (s k p : Bool) :
    ((words.drop 10).take 9 = ["והוא", "עד", "או", "ראה", "או", "ידע", "אם", "לא", "יגיד"]) ∧
    (silence224 s k p = true ↔ (s = true ∨ k = true) ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> cases p <;> decide

theorem consequence  :
    ((words.drop 0).take 4 = ["מה", "לנו", "ולצרה", "הזאת"] ∧
     (words.drop 22).take 6 = ["מה", "לנו", "לחוב", "בדמו", "של", "זה"]) ∧
    (first224 = reply224 ∧ second224 = reply224) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoWitnessScruples
