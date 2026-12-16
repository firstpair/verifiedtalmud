import VerifiedTalmud.Catalog
/-! 15a:7. Use abstract time units for the base interval and the added reach. The proposed explanation needs a positive difference to distinguish the cases. If reaching adds time, no common value fits both. The passage leaves the difficulty standing. -/
namespace Talmud.TheMissingClothDistinction
open Catalog

def words : List String := ["וכי", "תימא", "דאין", "עד", "בידה", "האי", "עד", "בידה", "ואין", "עד", "בידה", "מיבעי", "ליה", "קשיא"]

abbrev interval181 (base reach : Nat) (held : Bool) := if held then base else base + reach

theorem textualCase (b r : Nat) :
    ((words.drop 0).take 5 = ["וכי", "תימא", "דאין", "עד", "בידה"] ∧
     (words.drop 6).take 7 = ["עד", "בידה", "ואין", "עד", "בידה", "מיבעי", "ליה"]) ∧
    (interval181 b r true < interval181 b r false ↔ 0 < r) := by
  refine ⟨by decide, ?_⟩
  simp [interval181]

theorem consequence (b r t : Nat) :
    ((words.drop 6).take 8 = ["עד", "בידה", "ואין", "עד", "בידה", "מיבעי", "ליה", "קשיא"]) ∧
    (0 < r → ¬ (interval181 b r true = t ∧ interval181 b r false = t)) := by
  refine ⟨by decide, ?_⟩
  simp [interval181]; omega

end Talmud.TheMissingClothDistinction
