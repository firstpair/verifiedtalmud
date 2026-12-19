import VerifiedTalmud.Catalog
/-! 4b:1. Whence? They remain in their state. -/
namespace Talmud.LevitesForGenerations
open Catalog

def words : List String := ["ולדורות", "מנלן", "אמר", "קרא", "(במדבר", "ג,", "יב)", "והיו", "לי", "הלוים", "והיו", "בהווייתן", "יהו"]

abbrev permanent3745 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ולדורות", "מנלן"]) ∧
    (permanent3745 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["והיו", "בהווייתן", "יהו"]) ∧
    (permanent3745 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevitesForGenerations
