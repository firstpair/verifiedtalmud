import VerifiedTalmud.Catalog
/-! 4b:18 and 5a:1. Rabbi Yohanan introduces his reading at the page break. -/
namespace Talmud.TheReplyAcrossThePageOnSecretCharity
open Catalog

def opening : List String := ["אלא", "א\"ר", "יוחנן"]
def continuation : List String := ["אפילו", "עושה", "צדקה", "בסתר", "דכתיב", "(משלי", "כא,", "יד)", "מתן", "בסתר", "יכפה", "אף", "וגו'", "לא", "ינקה", "מדינה", "של", "גיהנם"]

def speaker1735 (p : Person) := p = «rabbi-yochanan-b-napacha» ∧ opening = ["אלא","א\"ר","יוחנן"]
abbrev exempt1735 (secretGift acquitted : Bool) := !secretGift || acquitted
theorem textualCase : (speaker1735 «rabbi-yochanan-b-napacha» ∧ continuation.take 4 = ["אפילו","עושה","צדקה","בסתר"]) ∧
    (continuation.drop 13 = ["לא","ינקה","מדינה","של","גיהנם"]) := by
  unfold speaker1735
  decide
theorem consequence (gift cleared : Bool) :
    (speaker1735 «rabbi-yochanan-b-napacha» ∧ (continuation.drop 8).take 4 = ["מתן","בסתר","יכפה","אף"]) ∧
    (exempt1735 gift cleared = false ↔ gift = true ∧ cleared = false) := by
  refine ⟨by unfold speaker1735; decide, ?_⟩
  cases gift <;> cases cleared <;> decide

end Talmud.TheReplyAcrossThePageOnSecretCharity
