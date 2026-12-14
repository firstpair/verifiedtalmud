import VerifiedTalmud.Catalog

namespace Talmud.PriceAsEvidenceInterpretation
open Catalog

/- SOURCE: Bava Batra 77b:7–8.
MODELING: Use yoke and oxen as possible senses in local usage. Price indicates the inclusive reading. Test only the role of price as additive evidence under Yehuda. -/

def including (p : Person) (yoke : Prop) (oxen : Prop) (price : Prop) := p=«rabbi-yehudah-b-ilai» ∧ oxen ∧ (¬yoke ∨ price)

def unaided (yoke : Prop) (oxen : Prop) := oxen ∧ ¬yoke

theorem decisiveEvidence (yoke : Prop) (oxen : Prop) (price : Prop) : including «rabbi-yehudah-b-ilai» yoke oxen price ∧ ¬unaided yoke oxen ↔ yoke ∧ oxen ∧ price := by
  unfold including unaided at *
  grind

theorem noLexicalAmbiguity (yoke : Prop) (oxen : Prop) : ¬(yoke ∧ oxen) → (including «rabbi-yehudah-b-ilai» yoke oxen False ↔ including «rabbi-yehudah-b-ilai» yoke oxen True) := by
  unfold including at *
  grind

end Talmud.PriceAsEvidenceInterpretation
