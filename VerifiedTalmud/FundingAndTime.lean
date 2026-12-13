import VerifiedTalmud.Catalog

namespace Talmud.FundingAndTime
open Catalog

/- SOURCE: Menachot 83a:10–12.
MODELING: Ḥisda derives the ordinary-funds restriction for the sin offering. Apply the baraita’s combined test, keeping daytime independently required even if inferred elsewhere. -/

def fundingAndTime (p : Person) (ordinary : Prop) (day : Prop) (right : Prop) := p=«rav-chisda» ∧ (ordinary ∧ day ∧ right)

theorem criterion (day : Prop) (right : Prop) : fundingAndTime «rav-chisda» True day right ∧ ¬fundingAndTime «rav-chisda» False day right ↔ day ∧ right := by
  unfold fundingAndTime at *
  grind

theorem consequence (day : Prop) (right : Prop) : ¬fundingAndTime «rav-chisda» True day right ∧ ¬fundingAndTime «rav-chisda» False day right ↔ ¬day ∨ ¬right := by
  unfold fundingAndTime at *
  grind

end Talmud.FundingAndTime
