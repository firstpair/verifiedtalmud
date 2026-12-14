import VerifiedTalmud.Catalog

namespace Talmud.TwoReferents
open Catalog

/- SOURCE: Bava Kamma 119a:9–10.
MODELING: Each flag selects the victim rather than the wrongdoer as antecedent. The report assigns opposite positions without specifying which sage took which one. -/

def report (a b : Person) (x y : Prop) := a=«rav-huna» ∧ b=«rav-chisda» ∧ ((x ∧ ¬y) ∨ (¬x ∧ y))

theorem oneIdentificationSettlesBoth (hunaVictim : Prop) (hisdaVictim : Prop) : report «rav-huna» «rav-chisda» hunaVictim hisdaVictim → (hisdaVictim ↔ ¬hunaVictim) := by
  unfold report at *
  grind

theorem symmetryOfEvidence (hunaVictim : Prop) : report «rav-huna» «rav-chisda» True False ∧ report «rav-huna» «rav-chisda» False True ∧ ¬report «rav-huna» «rav-chisda» hunaVictim hunaVictim := by
  unfold report at *
  grind

end Talmud.TwoReferents
