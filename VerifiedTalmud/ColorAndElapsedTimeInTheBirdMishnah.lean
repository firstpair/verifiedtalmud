import VerifiedTalmud.Catalog
/-! 56a:2. Restrict the comparison to the two colors given for the affected innards. Green disqualifies and red passes this test. For the separate crushing case in the mishnah, count completed hours of survival from the event to the later examination of eligibility at slaughter. -/
namespace Talmud.ColorAndElapsedTimeInTheBirdMishnah
open Catalog

def words : List String := ["מתני׳", "ואלו", "טרפות", "בעוף", "נקובת", "הוושט", "ופסוקת", "הגרגרת", "הכתה", "חולדה", "על", "ראשה", "מקום", "שעושה", "אותה", "טרפה", "ניקב", "הקורקבן", "ניקבו", "הדקין", "נפלה", "לאור", "ונחמרו", "בני", "מעיה", "אם", "ירוקים", "פסולים", "אם", "אדומים", "כשרים", "דרסה", "וטרפה", "בכותל", "או", "שריצצתה", "בהמה", "ומפרכסת", "ושהתה", "מעת", "לעת", "ושחטה", "כשרה:"]

inductive Color163 where | green | red deriving DecidableEq
abbrev fit163 (c : Color163) := c == .red
abbrev day163 (start finish : Nat) := start + 24 ≤ finish

theorem textualCase  :
    ((words.drop 20).take 11 = ["נפלה", "לאור", "ונחמרו", "בני", "מעיה", "אם", "ירוקים", "פסולים", "אם", "אדומים", "כשרים"]) ∧
    (fit163 .green = false ∧ fit163 .red = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s t : Nat) :
    ((words.drop 37).take 6 = ["ומפרכסת", "ושהתה", "מעת", "לעת", "ושחטה", "כשרה:"]) ∧
    ((¬ day163 s t ∧ day163 s (t+1)) ↔ t = s+23) := by
  refine ⟨by decide, ?_⟩
  unfold day163
  omega

end Talmud.ColorAndElapsedTimeInTheBirdMishnah
