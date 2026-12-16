import VerifiedTalmud.Catalog
/-! 105a:1. Assume no crowns were added. Liability in the stated comparison requires that neither letter still needs them. At any count meeting the numerical threshold, outstanding crowns still change the completion test. -/
namespace Talmud.TwoLettersStillNeedingCrowns
open Catalog

def words : List String := ["ועלו", "בידו", "שתים", "חייב", "והתנן", "פטור", "לא", "קשיא", "הא", "דבעי", "זיוני", "הא", "דלא", "בעי", "זיוני:"]

abbrev finished475 (needsCrowns : Bool) (letters : Nat) := !needsCrowns && decide (2 ≤ letters)

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["ועלו", "בידו", "שתים", "חייב", "והתנן", "פטור"] ∧
     (words.drop 8).take 7 = ["הא", "דבעי", "זיוני", "הא", "דלא", "בעי", "זיוני:"]) ∧
    (finished475 c 2 = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Nat) :
    ((words.drop 8).take 7 = ["הא", "דבעי", "זיוני", "הא", "דלא", "בעי", "זיוני:"]) ∧
    (2 ≤ n → finished475 true n ≠ finished475 false n) := by
  refine ⟨by decide, ?_⟩
  intro h; simp [finished475, h]

end Talmud.TwoLettersStillNeedingCrowns
