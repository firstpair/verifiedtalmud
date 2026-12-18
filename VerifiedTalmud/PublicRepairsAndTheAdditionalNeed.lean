import VerifiedTalmud.Catalog
/-! 5a:10–12. Use whole sea units and a valid inflow. Adding just the deficit reaches the threshold and any smaller amount fails. The warning underscores responsibility for neglected maintenance. Since roads and baths are already explicit, the conclusion includes excavation of cisterns needed by the community on intermediate days. -/
namespace Talmud.PublicRepairsAndTheAdditionalNeed
open Catalog

def paragraph10 : List String := ["לא", "לאתויי", "הא", "דתניא", "יוצאין", "לקווץ", "את", "הדרכים", "ולתקן", "את", "הרחובות", "ואת", "האסטרטאות", "ולמוד", "את", "המקואות", "וכל", "מקוה", "שאין", "בו", "ארבעים", "סאה", "מרגילין", "לתוכו", "ארבעים", "סאה"]
def paragraph11 : List String := ["ומנין", "שאם", "לא", "יצאו", "ועשו", "כל", "אלו", "שכל", "דמים", "שנשפכו", "שם", "מעלה", "עליהם", "הכתוב", "כאילו", "הם", "שפכום", "ת\"ל", "(דברים", "יט,", "י)", "והיה", "עליך", "דמים"]
def paragraph12 : List String := ["הא", "בהדיא", "קתני", "לה", "ומתקנין", "את", "הדרכים", "ואת", "הרחובות", "ואת", "המקואות", "ועושין", "כל", "צורכי", "רבים", "לאתויי", "מאי", "לאו", "לאתויי", "חפירה", "שמע", "מינה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev fill1463 (volume : Nat) := 40 - volume
abbrev public1463 (listed digging needed : Bool) := listed || (digging && needed)

theorem textualCase (v m : Nat) :
    ((words.drop 13).take 13 = ["ולמוד", "את", "המקואות", "וכל", "מקוה", "שאין", "בו", "ארבעים", "סאה", "מרגילין", "לתוכו", "ארבעים", "סאה"]) ∧
    (40 ≤ v + fill1463 v ∧ (m < fill1463 v → v + m < 40)) := by
  refine ⟨by decide, ?_⟩
  unfold fill1463
  omega

theorem consequence (l d n : Bool) :
    ((words.drop 33).take 10 = ["שכל", "דמים", "שנשפכו", "שם", "מעלה", "עליהם", "הכתוב", "כאילו", "הם", "שפכום"] ∧
     (words.drop 50).take 4 = ["הא", "בהדיא", "קתני", "לה"] ∧
     (words.drop 67).take 5 = ["לאו", "לאתויי", "חפירה", "שמע", "מינה:"]) ∧
    (public1463 l d n ≠ l ↔ l = false ∧ d = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> cases n <;> decide

end Talmud.PublicRepairsAndTheAdditionalNeed
