import VerifiedTalmud.Catalog
/-! 88a:6. The passage separates the earth’s fear from its subsequent quiet before invoking Reish Lakish to explain the fear. The ordered reading excludes simultaneous onset of the two states. Distinct stages for the two predicates require at least two positions in an inclusive sequence. Exactly two suffice when the stages are consecutive. -/
namespace Talmud.FearThenQuiet
open Catalog

def words : List String := ["אמר", "חזקיה", "מאי", "דכתיב", "(תהלים", "עו,", "ט)", "משמים", "השמעת", "דין", "ארץ", "יראה", "ושקטה", "אם", "יראה", "למה", "שקטה", "ואם", "שקטה", "למה", "יראה", "אלא", "בתחילה", "יראה", "ולבסוף", "שקטה", "ולמה", "יראה", "כדריש", "לקיש", "דאמר", "ריש", "לקיש", "מאי", "דכתיב", "(בראשית", "א,", "לא)", "ויהי", "ערב", "ויהי", "בקר", "יום", "הששי", "ה'", "יתירה", "למה", "לי", "מלמד", "שהתנה", "הקב\"ה", "עם", "מעשה", "בראשית", "ואמר", "להם", "אם", "ישראל", "מקבלים", "התורה", "אתם", "מתקיימין", "ואם", "לאו", "אני", "מחזיר", "אתכם", "לתוהו", "ובוהו:"]

def reading (firstFear finalCalm : Nat) := firstFear < finalCalm

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 31).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (f q : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 3 = ["ארץ", "יראה", "ושקטה"] ∧
     (words.drop 21).take 5 = ["אלא", "בתחילה", "יראה", "ולבסוף", "שקטה"] ∧
     (words.drop 26).take 4 = ["ולמה", "יראה", "כדריש", "לקיש"]) ∧
    (reading f q → f ≠ q ∧ ¬ reading q f) := by
  refine ⟨by decide, ?_⟩
  unfold reading
  omega

theorem consequence (f q : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 8 = ["אם", "יראה", "למה", "שקטה", "ואם", "שקטה", "למה", "יראה"] ∧
     (words.drop 22).take 4 = ["בתחילה", "יראה", "ולבסוף", "שקטה"]) ∧
    (reading f q → 2 ≤ q+1-f ∧ (q+1-f = 2 ↔ q = f+1)) := by
  refine ⟨by decide, ?_⟩
  unfold reading
  omega

end Talmud.FearThenQuiet
