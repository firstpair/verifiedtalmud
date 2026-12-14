import VerifiedTalmud.Catalog

namespace Talmud.FineCriteria
open Catalog

/- SOURCE: Ketubot 30a:4.
MODELING: Model Hisda’s two candidate tests for the fine with all other conditions fixed. Retention concerns whether the union could be maintained. -/

def first (p : Person) (betrothal : Prop) (fine : Prop) := p=«rav-chisda» ∧ (fine ↔ betrothal)

def second (p : Person) (retain : Prop) (fine : Prop) := p=«rav-chisda» ∧ (fine ↔ retain)

theorem jointVerdict (betrothal : Prop) (retain : Prop) (fine : Prop) : betrothal → retain → (first «rav-chisda» betrothal fine ∧ second «rav-chisda» retain fine ↔ fine) := by
  unfold first second at *
  grind

theorem inadequateDiscriminator (betrothal : Prop) (retain : Prop) (fine : Prop) : ¬(first «rav-chisda» betrothal fine ↔ second «rav-chisda» retain fine) ↔ ¬(betrothal ↔ retain) := by
  unfold first second at *
  grind

end Talmud.FineCriteria
