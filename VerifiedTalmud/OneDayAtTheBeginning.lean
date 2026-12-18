import VerifiedTalmud.Catalog
/-! 10b:1. The flag says whether the day is at the start of the year. One day counts as a year at the beginning. -/
namespace Talmud.OneDayAtTheBeginning
open Catalog

def words : List String := ["אינו", "דין", "שיום", "אחד", "עולה", "בתחלתה"]

abbrev countsYear2686 (beginning : Bool) : Bool := beginning

theorem textualCase  :
    ((words.drop 0).take 2 = ["אינו", "דין"]) ∧
    (countsYear2686 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["שיום", "אחד", "עולה", "בתחלתה"]) ∧
    (countsYear2686 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneDayAtTheBeginning
