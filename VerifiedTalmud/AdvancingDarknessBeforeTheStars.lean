import VerifiedTalmud.Catalog
/-! 2a:4–5. Compare only the dusk interval. Darkening marks the proposed earlier onset and stars the accepted end of day. The first morning verse is comparative. Test the later argument by taking a darkening sky before the stars appear. -/
namespace Talmud.AdvancingDarknessBeforeTheStars
open Catalog

def paragraph4 : List String := ["מיתיבי", "(שמואל", "ב", "כג,", "ד)", "וכאור", "בקר", "יזרח", "שמש", "אלמא", "אור", "יממא", "הוא", "מי", "כתיב", "אור", "בקר", "וכאור", "בקר", "כתיב", "והכי", "קאמר", "וכאור", "בקר", "בעולם", "הזה", "כעין", "זריחת", "שמש", "לצדיקים", "לעולם", "הבא"]
def paragraph5 : List String := ["מיתיבי", "(בראשית", "א,", "ה)", "ויקרא", "אלהים", "לאור", "יום", "אלמא", "אור", "יממא", "הוא", "הכי", "קאמר", "למאיר", "ובא", "קראו", "יום", "אלא", "מעתה", "ולחשך", "קרא", "לילה", "למחשיך", "ובא", "קרא", "לילה", "והא", "קיימא", "לן", "דעד", "צאת", "הכוכבים", "יממא", "הוא"]

def words : List String := paragraph4 ++ paragraph5
abbrev earlierNight (darkening stars : Bool) := darkening && !stars

theorem textualCase (d s : Bool) :
    ((words.drop 46).take 4 = ["למאיר", "ובא", "קראו", "יום"] ∧
     (words.drop 52).take 7 = ["ולחשך", "קרא", "לילה", "למחשיך", "ובא", "קרא", "לילה"] ∧
     (words.drop 62).take 5 = ["דעד", "צאת", "הכוכבים", "יממא", "הוא"]) ∧
    (earlierNight d s = true ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence  :
    ((words.drop 17).take 3 = ["וכאור", "בקר", "כתיב"] ∧
     (words.drop 50).take 5 = ["אלא", "מעתה", "ולחשך", "קרא", "לילה"] ∧
     (words.drop 59).take 8 = ["והא", "קיימא", "לן", "דעד", "צאת", "הכוכבים", "יממא", "הוא"]) ∧
    (earlierNight true false = true ∧ earlierNight true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdvancingDarknessBeforeTheStars
