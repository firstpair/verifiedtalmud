import VerifiedTalmud.Catalog
/-! 21b:4–5. Five: it crouched like a lion, was clear as the sun, was tangible, consumed wet like dry, and raised no smoke. The verse commands the priests to place fire; the first flag marks heavenly fire, which does not cancel the command. -/
namespace Talmud.FiveTraitsOfTheAltarFire
open Catalog

def paragraph4 : List String := ["אמר", "מר", "ועשן", "המערכה", "ומי", "הוה", "עשן", "במערכה", "והתניא", "חמשה", "דברים", "נאמרו", "באש", "של", "מערכה", "רבוצה", "כארי", "וברה", "כחמה", "ויש", "בה", "ממש", "ואוכלת", "לחין", "כיבשין", "ואינה", "מעלה", "עשן"]
def paragraph5 : List String := ["כי", "קא", "אמרינן", "בדהדיוט", "דתניא", "(ויקרא", "א,", "ז)", "ונתנו", "בני", "אהרן", "הכהן", "אש", "על", "המזבח", "אע\"פ", "שאש", "יורדת", "מן", "השמים", "מצוה", "להביא", "מן", "ההדיוט"]

def words : List String := paragraph4 ++ paragraph5
abbrev fireTraits : List String := ["crouching like a lion", "clear as the sun", "tangible", "consumes wet like dry", "raises no smoke"]
abbrev bringOrdinary (heavenFire verseCommands : Bool) := verseCommands

theorem textualCase  :
    ((words.drop 9).take 6 = ["חמשה", "דברים", "נאמרו", "באש", "של", "מערכה"]) ∧
    (fireTraits.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 48).take 4 = ["מצוה", "להביא", "מן", "ההדיוט"]) ∧
    (bringOrdinary h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.FiveTraitsOfTheAltarFire
