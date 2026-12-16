import VerifiedTalmud.Catalog
/-! 21b:6. Treat the chariot requirement as the horse ceiling. Even a treasury below the payroll allowance cannot enlarge it. Measure precious metals in payroll units. An excess in either category suffices independently of the other. -/
namespace Talmud.TwoIndependentRoyalAllowances
open Catalog

def words : List String := ["מתני׳", "לא", "ירבה", "לו", "סוסים", "אלא", "כדי", "מרכבתו", "וכסף", "וזהב", "לא", "ירבה", "לו", "מאד", "אלא", "כדי", "ליתן", "אספניא", "וכותב", "לו", "ס\"ת", "לשמו", "יוצא", "למלחמה", "מוציאה", "עמה", "נכנס", "הוא", "מכניסה", "עמו", "יושב", "בדין", "היא", "עמו", "מיסב", "היא", "כנגדו", "שנאמר", "(דברים", "יז,", "יט)", "והיתה", "עמו", "וקרא", "בו", "כל", "ימי", "חייו:"]

abbrev limits156 (horses chariot funds pay : Nat) := horses ≤ chariot ∧ funds ≤ pay

theorem textualCase (f p c : Nat) :
    ((words.drop 1).take 7 = ["לא", "ירבה", "לו", "סוסים", "אלא", "כדי", "מרכבתו"]) ∧
    (f ≤ p → limits156 c c f p ∧ ¬ limits156 (c+1) c f p) := by
  refine ⟨by decide, ?_⟩
  unfold limits156
  omega

theorem consequence (h c f p : Nat) :
    ((words.drop 8).take 10 = ["וכסף", "וזהב", "לא", "ירבה", "לו", "מאד", "אלא", "כדי", "ליתן", "אספניא"]) ∧
    (¬ limits156 h c f p ↔ c < h ∨ p < f) := by
  refine ⟨by decide, ?_⟩
  unfold limits156
  omega

end Talmud.TwoIndependentRoyalAllowances
