import VerifiedTalmud.Catalog
/-! 58a:4–6. Represent the courtyard as two squares of fifty cubits per side. Compare squared lengths without rounding the area. Use the directions of bias in the Tosefta without assigning an amount to stretching or sagging. -/
namespace Talmud.TheTwoUsesOfFifty
open Catalog

def paragraph4 : List String := ["האי", "מיבעי", "ליה", "ליטול", "חמשים", "ולסבב", "חמשים"]
def paragraph5 : List String := ["א\"כ", "לימא", "קרא", "חמשים", "חמשים", "מאי", "חמשים", "בחמשים", "שמעת", "מינה", "תרתי:"]
def paragraph6 : List String := ["לא", "פחות", "ולא", "יותר:", "תנא", "לא", "פחות", "מפני", "שמרבה", "ולא", "יותר", "מפני", "שממעט"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev courtyard := 2 * (50 * 50)
abbrev increases (length : Nat) : Prop := length < 50
abbrev reduces (length : Nat) : Prop := 50 < length

theorem textualCase  :
    ((words.drop 3).take 4 = ["ליטול", "חמשים", "ולסבב", "חמשים"] ∧
     (words.drop 15).take 3 = ["שמעת", "מינה", "תרתי:"]) ∧
    (70 * 70 < courtyard ∧ courtyard < 71 * 71) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 23).take 8 = ["לא", "פחות", "מפני", "שמרבה", "ולא", "יותר", "מפני", "שממעט"]) ∧
    (¬ increases n ∧ ¬ reduces n ↔ n = 50) := by
  refine ⟨by decide, ?_⟩
  unfold increases reduces
  omega

end Talmud.TheTwoUsesOfFifty
