import VerifiedTalmud.Catalog
/-! 4b:13–16. Count the opening day as one and include the final day of Sukkot for making up the offering. Compare the seven-day Passover window with the eight-day alternative in the reasoning about Shavuot. -/
namespace Talmud.TheSmallerFestivalWindow
open Catalog

def paragraph13 : List String := ["אימור", "דאמרינן", "שמיני", "רגל", "בפני", "עצמו", "לענין", "פז\"ר", "קש\"ב", "אבל", "לעניין", "תשלומין", "דברי", "הכל", "תשלומין", "דראשון", "הוא"]
def paragraph14 : List String := ["דתנן", "מי", "שלא", "חג", "יום", "טוב", "הראשון", "של", "חג", "חוגג", "את", "כל", "הרגל", "ויום", "טוב", "האחרון", "של", "חג"]
def paragraph15 : List String := ["תפשת", "מרובה", "לא", "תפשת", "תפשת", "מועט", "תפשת"]
def paragraph16 : List String := ["אלא", "למאי", "הלכתא", "כתביה", "רחמנא", "לחג", "הסוכות", "לאקושיה", "לחג", "המצות"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev withinDays (limit day : Nat) : Prop := 1 ≤ day ∧ day ≤ limit

theorem textualCase (d : Nat) :
    ((words.drop 9).take 8 = ["אבל", "לעניין", "תשלומין", "דברי", "הכל", "תשלומין", "דראשון", "הוא"] ∧
     (words.drop 30).take 5 = ["ויום", "טוב", "האחרון", "של", "חג"]) ∧
    (withinDays 8 d ∧ ¬ withinDays 7 d ↔ d = 8) := by
  refine ⟨by decide, ?_⟩
  unfold withinDays
  omega

theorem consequence (d : Nat) :
    ((words.drop 35).take 7 = ["תפשת", "מרובה", "לא", "תפשת", "תפשת", "מועט", "תפשת"]) ∧
    (withinDays 7 d ∧ withinDays 8 d ↔ withinDays 7 d) := by
  refine ⟨by decide, ?_⟩
  unfold withinDays
  omega

end Talmud.TheSmallerFestivalWindow
