import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoReferents
open Catalog

/- SOURCE: Bava Kamma 119a:9–10.
MODELING: Each flag selects the victim rather than the wrongdoer as antecedent. The report assigns opposite positions without specifying which sage took which one. -/

def report (a b : Person) (x y : Prop) := a=«rav-huna» ∧ b=«rav-chisda» ∧ ((x ∧ ¬y) ∨ (¬x ∧ y))

def attribution9 : List String := ["(איוב", "כז,", "ח)", "כי", "מה", "תקות", "חנף", "כי", "יבצע", "כי", "ישל", "אלוה", "נפשו", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "נפשו", "דנגזל", "וח\"א", "נפשו", "של", "גזלן"]

def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((attribution9.drop 0).take 1 = ["(איוב"]) else
  false

theorem oneIdentificationSettlesBoth (hunaVictim : Prop) (hisdaVictim : Prop) : (participant «book-of-job» = true) ∧
    (report «rav-huna» «rav-chisda» hunaVictim hisdaVictim → (hisdaVictim ↔ ¬hunaVictim)) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

theorem symmetryOfEvidence (hunaVictim : Prop) : (participant «book-of-job» = true) ∧
    (report «rav-huna» «rav-chisda» True False ∧ report «rav-huna» «rav-chisda» False True ∧ ¬report «rav-huna» «rav-chisda» hunaVictim hunaVictim) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

end Talmud.TwoReferents
