import VerifiedTalmud.Catalog
/-! 25b:2–4. Record death and grazing respectively for the sin-offering case and its guilt-offering counterpart. For the guilt-offering substitute compare the tentative tradition-only inference with the stated scriptural consequence. -/
namespace Talmud.WhatTheVerseAddsToTheGrazingTradition
open Catalog

def paragraph2 : List String := ["קתני", "יכול", "אף", "ולד", "חטאת", "ותמורת", "אשם", "כן", "ת\"ל", "רק", "למה", "לי", "קרא", "הילכתא", "גמירי", "לה", "ולד", "חטאת", "למיתה", "אזיל", "הכי", "נמי", "וקרא", "לאשם", "הוא", "דאתא"]
def paragraph3 : List String := ["אשם", "נמי", "הילכתא", "גמירי", "לה", "כל", "שאילו", "בחטאת", "מתה", "באשם", "רועה"]
def paragraph4 : List String := ["אלא", "אי", "מהילכתא", "הוה", "אמינא", "הילכתא", "ואי", "אקריביה", "לא", "ליחייב", "עליה", "ולא", "כלום", "קמ\"ל", "קרא", "דאי", "מקריב", "ליה", "קאים", "עליה", "בעשה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev disposition (sin : Bool) := (sin,!sin)
abbrev positiveBreach (verse offered : Bool) := verse && offered

theorem textualCase (s : Bool) :
    ((words.drop 16).take 4 = ["ולד", "חטאת", "למיתה", "אזיל"] ∧
     (words.drop 31).take 6 = ["כל", "שאילו", "בחטאת", "מתה", "באשם", "רועה"]) ∧
    ((disposition s).1 = (disposition (!s)).2 ∧ (disposition s).1 ≠ (disposition s).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    ((words.drop 38).take 4 = ["אי", "מהילכתא", "הוה", "אמינא"] ∧
     (words.drop 50).take 8 = ["קמ\"ל", "קרא", "דאי", "מקריב", "ליה", "קאים", "עליה", "בעשה:"]) ∧
    ((positiveBreach true o ≠ positiveBreach false o) ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhatTheVerseAddsToTheGrazingTradition
