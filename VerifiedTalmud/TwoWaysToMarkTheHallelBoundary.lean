import VerifiedTalmud.Catalog
/-! 117a:24. Use the last line of one psalm inclusively and the first line of the next exclusively. Both reports then locate the same break within each school, despite citing different verses. For either way of describing each stopping point, the second school completes exactly one more psalm than the first. The calculation models the proposed conventions without assigning either house to an individual speaker. -/
namespace Talmud.TwoWaysToMarkTheHallelBoundary
open Catalog

def words : List String := ["נימא", "כתנאי", "עד", "היכן", "הוא", "אומר", "בית", "שמאי", "אומרים", "עד", "(תהלים", "קיג,", "ט)", "אם", "הבנים", "שמחה", "ובית", "הלל", "אומרים", "עד", "(תהלים", "קיד,", "ח)", "חלמיש", "למעינו", "מים", "ותניא", "אידך", "עד", "היכן", "הוא", "אומר", "בית", "שמאי", "אומרים", "עד", "(תהלים", "קיד,", "א)", "בצאת", "ישראל", "ממצרים", "ובית", "הלל", "אומרים", "עד", "(תהלים", "קטו,", "א)", "לא", "לנו", "ה'", "לא", "לנו"]

def endpoint (school inclusiveReport : Bool) := if school then (if inclusiveReport then 114 else 115) else (if inclusiveReport then 113 else 114)
def lastPsalm (school inclusiveReport : Bool) := endpoint school inclusiveReport - (!inclusiveReport).toNat

theorem textualCase (s : Bool) :
    ((words.drop 13).take 3 = ["אם", "הבנים", "שמחה"] ∧
     (words.drop 39).take 3 = ["בצאת", "ישראל", "ממצרים"] ∧
     (words.drop 23).take 3 = ["חלמיש", "למעינו", "מים"] ∧
     (words.drop 49).take 5 = ["לא", "לנו", "ה'", "לא", "לנו"]) ∧
    (lastPsalm s true = lastPsalm s false ∧ endpoint s true ≠ endpoint s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 6).take 3 = ["בית", "שמאי", "אומרים"] ∧
     (words.drop 16).take 3 = ["ובית", "הלל", "אומרים"] ∧
     (words.drop 2).take 4 = ["עד", "היכן", "הוא", "אומר"]) ∧
    (lastPsalm true a = lastPsalm false b + 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoWaysToMarkTheHallelBoundary
