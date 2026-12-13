import VerifiedTalmud.Catalog

namespace Talmud.ScrollRepository
open Catalog

/- SOURCE: Megillah 26b:16.
MODELING: For a worn scroll combine Rava’s placement and Aha’s vessel. Treat advanced scholars and repeaters of laws as alternative sufficient qualifications in the listed cases. -/

def suitable (p q : Person) (advanced repeater clay : Prop) := p=rava ∧ q=«rav-aha-b-yaakov» ∧ (advanced ∨ repeater) ∧ clay

theorem extensionCase (a r c : Prop) : suitable rava «rav-aha-b-yaakov» a r c ∧ ¬suitable rava «rav-aha-b-yaakov» a False c ↔ ¬a ∧ r ∧ c := by
  unfold suitable at *
  grind

theorem common (a r c : Prop) : suitable rava «rav-aha-b-yaakov» a True c ∧ suitable rava «rav-aha-b-yaakov» True r c ↔ c := by
  unfold suitable at *
  grind

end Talmud.ScrollRepository
