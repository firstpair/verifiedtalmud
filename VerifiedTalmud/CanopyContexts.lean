import VerifiedTalmud.Catalog

namespace Talmud.CanopyContexts
open Catalog

/- SOURCE: Shabbat 138a:12–13.
MODELING: Treat Rav's answers as indexed to the named bed and canopy types. The prepared canopy is Rami's exception. -/

def bed (p : Person) (folding : Prop) := p=rav ∧ ¬folding

def canopy (p : Person) (prepared : Prop) := p=rav ∧ prepared

theorem ordinaryContrast (folding : Prop) (prepared : Prop) : bed rav folding ∧ ¬canopy rav prepared ↔ ¬folding ∧ ¬prepared := by
  unfold bed canopy at *
  grind

theorem agreementConditions (folding : Prop) (prepared : Prop) : (bed rav folding ↔ canopy rav prepared) ↔ (folding ↔ ¬prepared) := by
  unfold bed canopy at *
  grind

end Talmud.CanopyContexts
