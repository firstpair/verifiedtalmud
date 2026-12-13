import VerifiedTalmud.Catalog

namespace Talmud.EulogyResponse
open Catalog

/- SOURCE: Shabbat 153a:2.
MODELING: Read Rav's request as an effort to prompt a response. The reply distinguishes the audience actually responding from the effort alone. Model only the positive sign described. -/

def evidence (p : Person) (urged : Prop) (responded : Prop) (sign : Prop) := p=rav ∧ (sign ↔ urged ∧ responded)

def effortOnly (urged : Prop) (sign : Prop) := sign ↔ urged

theorem effortDoesNotEstablishTheSign (urged : Prop) (responded : Prop) (sign : Prop) : evidence rav urged responded sign → (¬effortOnly urged sign ↔ urged ∧ ¬responded) := by
  unfold evidence effortOnly at *
  grind

theorem twoEulogies (responded : Prop) (sign : Prop) : evidence rav True responded sign → ∀ r s : Prop, evidence rav True r s → (¬(sign ↔ s) ↔ ¬(responded ↔ r)) := by
  unfold evidence at *
  grind

end Talmud.EulogyResponse
