import VerifiedTalmud.Catalog

namespace Talmud.RoofConflict
open Catalog

/- SOURCE: Shabbat 5a:1–2.
MODELING: Use Rabbi's covered private-domain case and Rav's exemption in a covered public domain. Treat covered public and private domains as mutually exclusive. -/

def filled (p : Person) (covered : Prop) (publicPlace : Prop) := p=rabi ∧ covered ∧ ¬publicPlace

def exempt (p : Person) (covered : Prop) (publicPlace : Prop) (liable : Prop) := p=rav ∧ (covered ∧ publicPlace → ¬liable)

theorem noPublicSolution (covered : Prop) (publicPlace : Prop) (liable : Prop) : filled rabi covered publicPlace → exempt rav covered publicPlace liable ∧ ¬publicPlace := by
  unfold filled exempt at *
  grind

theorem whichRoofRemains (covered : Prop) (publicPlace : Prop) (liable : Prop) : covered → liable → (exempt rav covered publicPlace liable ↔ filled rabi covered publicPlace) := by
  unfold filled exempt at *
  grind

end Talmud.RoofConflict
