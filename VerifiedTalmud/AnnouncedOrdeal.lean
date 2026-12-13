import VerifiedTalmud.Catalog

namespace Talmud.AnnouncedOrdeal
open Catalog

/- SOURCE: Sanhedrin 107a:2–3.
MODELING: Use David’s request, warning and failure in Rav’s argument as one counterexample. Do not infer that every voluntary test ends in failure. -/

def incident (p : Person) (requested : Prop) (warned : Prop) (passed : Prop) := p=«king-david» ∧ requested ∧ warned ∧ ¬passed

theorem brokenGuarantee (requested : Prop) (warned : Prop) (passed : Prop) : incident «king-david» requested warned passed → ¬(requested ∧ warned → passed) := by
  unfold incident at *
  grind

theorem missingSafeguard (safe : Prop) (requested warned passed : Prop) : incident «king-david» requested warned passed → (requested ∧ safe → passed) → ¬safe := by
  unfold incident at *
  grind

end Talmud.AnnouncedOrdeal
