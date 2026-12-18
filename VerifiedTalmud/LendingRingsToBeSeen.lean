import VerifiedTalmud.Catalog
/-! 33a:4. The flag says whether the borrower wants to be seen in them. Yes. -/
namespace Talmud.LendingRingsToBeSeen
open Catalog

def words : List String := ["תא", "שמע", "אבל", "משאיל", "לו", "חלוק", "וטלית", "נזמים", "וטבעות", "היכי", "דמי", "אילימא", "שלא", "ליראות", "בהן", "צריכא", "למימר", "אלא", "לאו", "אפילו", "ליראות", "בהן", "וקתני", "משאילו"]

abbrev lend3019 (toBeSeen : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 2).take 7 = ["אבל", "משאיל", "לו", "חלוק", "וטלית", "נזמים", "וטבעות"]) ∧
    (lend3019 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["אלא", "לאו", "אפילו", "ליראות", "בהן", "וקתני", "משאילו"]) ∧
    (lend3019 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LendingRingsToBeSeen
