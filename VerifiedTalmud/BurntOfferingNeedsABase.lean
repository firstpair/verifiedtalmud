import VerifiedTalmud.Catalog
/-! 65a:1. The flag says whether it is a burnt offering. It requires a base. -/
namespace Talmud.BurntOfferingNeedsABase
open Catalog

def words : List String := ["ועולה", "גופה", "מנלן", "אמר", "קרא", "(ויקרא", "ד,", "ז)", "אל", "יסוד", "מזבח", "העולה", "אלמא", "עולה", "טעונה", "יסוד:"]

abbrev base3363 (burnt : Bool) : Bool := burnt

theorem textualCase  :
    ((words.drop 0).take 3 = ["ועולה", "גופה", "מנלן"]) ∧
    (base3363 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["אלמא", "עולה", "טעונה", "יסוד:"]) ∧
    (base3363 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurntOfferingNeedsABase
