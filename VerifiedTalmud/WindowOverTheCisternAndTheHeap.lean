import VerifiedTalmud.Catalog
/-! 99b:10–11. Measure the rim and heap separately in handbreadths. Assume a window above each and hold other domain conditions fixed. Model only the ten-handbreadth height criterion. Let h denote the lower height and assume the other already qualifies. -/
namespace Talmud.WindowOverTheCisternAndTheHeap
open Catalog

def paragraph10 : List String := ["מתני׳", "בור", "ברה\"ר", "וחולייתו", "גבוה", "י'", "טפחים", "חלון", "שעל", "גביו", "ממלאין", "הימנו", "בשבת", "אשפה"]
def paragraph11 : List String := ["ברה\"ר", "גבוה", "י'", "טפחים", "חלון", "שעל", "גביו", "שופכין", "לתוכה", "מים", "בשבת:"]

def words : List String := paragraph10 ++ paragraph11
abbrev reaches1933 (h : Nat) := 10 ≤ h

theorem textualCase (r h : Nat) :
    ((words.drop 3).take 4 = ["וחולייתו", "גבוה", "י'", "טפחים"] ∧
     (words.drop 10).take 3 = ["ממלאין", "הימנו", "בשבת"] ∧
     (words.drop 21).take 4 = ["שופכין", "לתוכה", "מים", "בשבת:"]) ∧
    (reaches1933 r ∧ reaches1933 h ↔ 10 ≤ min r h) := by
  refine ⟨by decide, ?_⟩
  unfold reaches1933
  omega

theorem consequence (h : Nat) :
    ((words.drop 7).take 4 = ["חלון", "שעל", "גביו", "ממלאין"] ∧
     (words.drop 18).take 4 = ["חלון", "שעל", "גביו", "שופכין"]) ∧
    (¬ reaches1933 h ∧ reaches1933 (h+1) ↔ h = 9) := by
  refine ⟨by decide, ?_⟩
  unfold reaches1933
  omega

end Talmud.WindowOverTheCisternAndTheHeap
