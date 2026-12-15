import VerifiedTalmud.Catalog
/-! 79b:6–8. Model the premise that an equal or smaller egg measure would have been named instead. Retain the lower bound supplied by the olive. Use arbitrary units. Give the ordinary date the egg measure, and exhibit both equality and strict excess for the large date as possible replies. -/
namespace Talmud.ASeparateMeasureForTheLargeDate
open Catalog

def paragraph6 : List String := ["והוינן", "בה", "מ\"ט", "דב\"ש", "נכתוב", "רחמנא", "חמץ", "ולא", "בעי", "שאור", "ואנא", "אמינא", "ומה", "חמץ", "שאין", "חמוצו", "קשה", "אסור", "בכזית", "שאור", "שחמוצו", "קשה", "לא", "כל", "שכן", "מדפלגינהו", "רחמנא", "לימדה", "לך", "שיעורו", "של", "זה", "לא", "כשיעורו", "של", "זה", "שאור", "בכזית", "וחמץ", "בככותבת"]
def paragraph7 : List String := ["ואי", "ס\"ד", "כותבת", "הגסה", "שאמרו", "יתירה", "מכביצה", "מכדי", "ב\"ש", "אשיעורא", "דנפיש", "מכזית", "קא", "מהדרי", "ליתני", "כביצה", "ואי", "נמי", "כי", "הדדי", "נינהו", "ניתני", "כביצה", "אלא", "לאו", "שמע", "מינה", "כותבת", "פחותה", "מכביצה"]
def paragraph8 : List String := ["ממאי", "דילמא", "לעולם", "אימא", "לך", "כותבת", "הגסה", "שאמרו", "יתירה", "מכביצה", "הא", "סתמא", "כביצה", "ואי", "נמי", "כי", "הדדי", "נינהו", "וחדא", "מינייהו", "נקט"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev firstArgument (olive date egg : Nat) := olive < date ∧ (egg ≤ date → False)
abbrev alternative (ordinary large egg : Nat) := ordinary = egg ∧ egg ≤ large

theorem textualCase (o d e : Nat) :
    ((words.drop 36).take 4 = ["שאור", "בכזית", "וחמץ", "בככותבת"] ∧
     (words.drop 63).take 7 = ["אלא", "לאו", "שמע", "מינה", "כותבת", "פחותה", "מכביצה"]) ∧
    (firstArgument o d e → o < d ∧ d < e) := by
  refine ⟨by decide, ?_⟩
  intro h; exact ⟨h.1, Nat.lt_of_not_ge h.2⟩

theorem consequence (e : Nat) :
    ((words.drop 80).take 3 = ["הא", "סתמא", "כביצה"] ∧
     (words.drop 83).take 8 = ["ואי", "נמי", "כי", "הדדי", "נינהו", "וחדא", "מינייהו", "נקט"]) ∧
    (alternative e (e+1) e ∧ alternative e e e ∧ ¬ (e+1 < e)) := by
  refine ⟨by decide, ?_⟩
  unfold alternative; omega

end Talmud.ASeparateMeasureForTheLargeDate
