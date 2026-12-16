import VerifiedTalmud.Catalog
/-! 98a:18. The preceding reports give sixty and one hundred times the forbidden volume. Meeting the higher threshold suffices on either account. At sixty times a positive amount the reports diverge despite citing the same cooked foreleg. -/
namespace Talmud.TwoRatiosFromTheForeleg
open Catalog

def words : List String := ["ושניהם", "לא", "למדוה", "אלא", "מזרוע", "בשלה", "דכתיב", "(במדבר", "ו,", "יט)", "ולקח", "הכהן", "את", "הזרוע", "בשלה", "וגו'", "ותניא", "בשלה"]

abbrev sufficient594 (ratio forbidden permitted : Nat) := ratio*forbidden ≤ permitted

theorem textualCase (f p : Nat) :
    ((words.drop 0).take 6 = ["ושניהם", "לא", "למדוה", "אלא", "מזרוע", "בשלה"]) ∧
    (sufficient594 100 f p → sufficient594 60 f p) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient594; omega

theorem consequence (f : Nat) :
    ((words.drop 10).take 5 = ["ולקח", "הכהן", "את", "הזרוע", "בשלה"]) ∧
    (0 < f → sufficient594 60 f (60*f) ∧ ¬ sufficient594 100 f (60*f)) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient594; omega

end Talmud.TwoRatiosFromTheForeleg
