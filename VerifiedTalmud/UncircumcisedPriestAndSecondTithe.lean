import VerifiedTalmud.Catalog
/-! 73a:2–4. The first flag marks a stricter source; the second marks a stricter target. A stricter law may be learned from a lighter one, but not the reverse. Food codes: 0 second tithe, 1 teruma, 2 first fruits. -/
namespace Talmud.UncircumcisedPriestAndSecondTithe
open Catalog

def paragraph2 : List String := ["בעו", "מיניה", "מרב", "ששת", "ערל", "מהו", "במעשר", "כי", "היכי", "דיליף", "פסח", "ממעשר", "לענין", "אנינות", "יליף", "נמי", "מעשר", "מפסח", "לענין", "ערלות"]
def paragraph3 : List String := ["או", "דלמא", "חמור", "מקל", "יליף", "קל", "מחמור", "לא", "יליף"]
def paragraph4 : List String := ["אמר", "להו", "תניתוה", "התרומה", "והבכורים", "חייבים", "עליהן", "מיתה", "וחומש", "ואסורין", "לזרים"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev canLearn (sourceStrict targetStrict : Bool) : Bool := targetStrict || !sourceStrict
abbrev deathPenalty (food : Nat) : Bool := decide (food ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 1 = ["ששת"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 7 = ["חמור", "מקל", "יליף", "קל", "מחמור", "לא", "יליף"]) ∧
    (canLearn true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 32).take 6 = ["התרומה", "והבכורים", "חייבים", "עליהן", "מיתה", "וחומש"]) ∧
    (deathPenalty 1 = true ∧ deathPenalty 2 = true ∧ deathPenalty 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncircumcisedPriestAndSecondTithe
