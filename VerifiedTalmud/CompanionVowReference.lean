import VerifiedTalmud.Catalog
/-! 13a:9. The first flag selects the reading that refers to the speaker’s statement. The other flags say whether the condition implied by each reading is fulfilled. The question put to Abaye has practical force only where the readings diverge. -/
namespace Talmud.CompanionVowReference
open Catalog

def words : List String := ["בעא", "מיניה", "בן", "רחומי", "מאביי", "הריני", "נזיר", "לכשיהא", "לי", "בן", "ושמע", "חבירו", "ואמר", "ועלי", "מהו", "אדיבוריה", "משמע", "או", "אגופיה", "משמע"]

abbrev trigger (speech a b : Bool) := if speech then a else b

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["מאביי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 5 = ["אדיבוריה", "משמע", "או", "אגופיה", "משמע"]) ∧
    (trigger true a b = trigger false a b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 10).take 5 = ["ושמע", "חבירו", "ואמר", "ועלי", "מהו"]) ∧
    (trigger s a a = a) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.CompanionVowReference
