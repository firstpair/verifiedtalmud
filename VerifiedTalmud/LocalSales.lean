import VerifiedTalmud.Catalog

namespace Talmud.LocalSales
open Catalog

/- SOURCE: Avodah Zarah 16a:14–16.
MODELING: Compare Rav’s prohibition for a fit large animal with the proposed customary rule. Apply the separate public harm exclusion and leave the alternative reporter unresolved. -/

def strictCase (p : Person) (fit : Prop) (allowed : Prop) := p=rav ∧ (fit → ¬allowed)

def custom (accustomed : Prop) (hazard : Prop) (allowed : Prop) := allowed ↔ accustomed ∧ ¬hazard

theorem conflictDomain (accustomed : Prop) (fit : Prop) (hazard : Prop) (allowed : Prop) : custom accustomed hazard allowed → (¬strictCase rav fit allowed ↔ fit ∧ accustomed ∧ ¬hazard) := by
  unfold strictCase custom at *
  grind

theorem scopeOfConcession (accustomed : Prop) (fit : Prop) (hazard : Prop) (allowed : Prop) : strictCase rav fit allowed → custom accustomed hazard allowed → allowed → ¬fit ∧ ¬hazard := by
  unfold strictCase custom at *
  grind

end Talmud.LocalSales
