import VerifiedTalmud.Catalog

namespace Talmud.AnalogySources
open Catalog

/- SOURCE: Sanhedrin 54b:21–22.
MODELING: Compare only the abstract transfer principles for legal classification. Rav uses the first role as standard while Shmuel invokes the scriptural parallel. No treatment of sanctions or concrete cases. -/

def same (p : Person) (firstRole : Prop) (secondRole : Prop) := p=rav ∧ (firstRole ↔ secondRole)

def verse (p : Person) (parallel : Prop) (secondRole : Prop) := p=«shmuel-(amora)» ∧ (parallel ↔ secondRole)

theorem conflictCriterion (firstRole : Prop) (parallel : Prop) (secondRole : Prop) : ¬(same rav firstRole secondRole ↔ verse «shmuel-(amora)» parallel secondRole) ↔ ¬(firstRole ↔ parallel) := by
  unfold same verse at *
  grind

theorem reconstructingTheTarget (firstRole : Prop) (parallel : Prop) (secondRole : Prop) : firstRole → ¬same rav firstRole secondRole → verse «shmuel-(amora)» parallel secondRole → ¬secondRole ∧ ¬parallel := by
  unfold same verse at *
  grind

end Talmud.AnalogySources
