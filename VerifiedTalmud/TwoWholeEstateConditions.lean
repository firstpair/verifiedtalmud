import VerifiedTalmud.Catalog
/-! 150b:6–7. Measure the wife’s grant in discrete units. Assume the sons receive the rest under the same disposition. Reserve denotes property left outside the disposition. Compare only the thresholds stated here and assume a positive grant to the wife. -/
namespace Talmud.TwoWholeEstateConditions
open Catalog

def paragraph6 : List String := ["בניו", "דתנן", "הכותב", "כל", "נכסיו", "לבניו", "וכתב", "לאשתו", "קרקע", "כל", "שהוא", "אבדה", "כתובתה"]
def paragraph7 : List String := ["מברחת", "דאמר", "מר", "מברחת", "צריכה", "שתכתוב", "כל", "נכסיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev forfeits (reserve wifeLand : Nat) := reserve = 0 ∧ 0 < wifeLand
abbrev shelter (reserve : Nat) := reserve = 0

theorem textualCase (w : Nat) :
    ((words.drop 2).take 11 = ["הכותב", "כל", "נכסיו", "לבניו", "וכתב", "לאשתו", "קרקע", "כל", "שהוא", "אבדה", "כתובתה"]) ∧
    (forfeits 0 w ↔ 1 ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold forfeits
  omega

theorem consequence (w r : Nat) :
    ((words.drop 16).take 5 = ["מברחת", "צריכה", "שתכתוב", "כל", "נכסיה"]) ∧
    (0 < w → (forfeits r w ↔ shelter r) ∧ (¬ shelter r ↔ 0 < r)) := by
  refine ⟨by decide, ?_⟩
  unfold forfeits shelter
  omega

end Talmud.TwoWholeEstateConditions
