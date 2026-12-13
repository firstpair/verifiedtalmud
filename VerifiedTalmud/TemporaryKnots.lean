import VerifiedTalmud.Catalog

namespace Talmud.TemporaryKnots
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 15:2:4.
MODELING: Compare Judah’s apparent exemption to Zeira’s two-condition formulation, allowing nonpermanent knots of more than momentary duration. -/

def plain (p : Person) (permanent : Prop) (liable : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬permanent → ¬liable)

def limited (p : Person) (permanent : Prop) (brief : Prop) (liable : Prop) := p=«rav-zera» ∧ (¬permanent ∧ brief → ¬liable)

theorem additionalScope (permanent : Prop) (brief : Prop) (liable : Prop) : limited «rav-zera» permanent brief liable ∧ ¬plain «rabbi-yehudah-b-ilai» permanent liable ↔ ¬permanent ∧ ¬brief ∧ liable := by
  unfold plain limited at *
  grind

theorem potentialDivergence (permanent : Prop) (brief : Prop) : (∃ l : Prop, limited «rav-zera» permanent brief l ∧ ¬plain «rabbi-yehudah-b-ilai» permanent l) ↔ ¬permanent ∧ ¬brief := by
  unfold limited plain
  constructor
  · rintro ⟨l,h⟩; grind
  · intro h; exact ⟨True, by grind⟩

end Talmud.TemporaryKnots
