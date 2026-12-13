import VerifiedTalmud.Catalog

namespace Talmud.CustomaryInsulation
open Catalog

/- SOURCE: Shabbat 51a:3–4.
MODELING: Compare Shmuel's permission with the limited inference Abaye says one might draw from the water vessel. Evaluate positive coverage only. -/

def general (p : Person) (cold : Prop) := p=«shmuel-(amora)» ∧ cold

def limited (p : Person) (cold : Prop) (usual : Prop) := p=abaye ∧ cold ∧ ¬usual

theorem newCase (cold : Prop) (usual : Prop) : general «shmuel-(amora)» cold ∧ ¬limited abaye cold usual ↔ cold ∧ usual := by
  unfold general limited at *
  grind

theorem testingASourceExample (cold : Prop) (usual : Prop) : ¬usual → (general «shmuel-(amora)» cold ↔ limited abaye cold usual) := by
  unfold general limited at *
  grind

end Talmud.CustomaryInsulation
