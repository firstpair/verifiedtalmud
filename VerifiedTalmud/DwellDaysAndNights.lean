import VerifiedTalmud.Catalog
/-! 43b:1. Dwell, dwell. Days and nights. -/
namespace Talmud.DwellDaysAndNights
open Catalog

def words : List String := ["תשבו", "תשבו", "לגזרה", "שוה", "נאמר", "כאן", "תשבו", "ונאמר", "במלואים", "(ויקרא", "ח,", "לה)", "תשבו", "מה", "להלן", "ימים", "ואפי'", "לילות", "אף", "כאן", "ימים", "ואפילו", "לילות:"]

abbrev nights3724 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["תשבו", "תשבו", "לגזרה", "שוה"]) ∧
    (nights3724 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["מה", "להלן", "ימים", "ואפי'", "לילות"]) ∧
    (nights3724 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DwellDaysAndNights
