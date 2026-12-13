import VerifiedTalmud.Catalog

namespace Talmud.NehardeaDetour
open Catalog

/- SOURCE: Taanit 20b:6.
MODELING: Compare Shmuel's proposal to follow the customary route and Rav's response in the presence of Rav Adda. Treat this as the narrative's distinction only. -/

def proposal (p : Person) (detour : Prop) (usual : Prop) := p=«shmuel-(amora)» ∧ (usual → detour)

def reply (p : Person) (companion : Prop) (detour : Prop) := p=rav ∧ (companion → ¬detour)

theorem jointConflict (companion : Prop) (detour : Prop) (usual : Prop) : usual → companion → ¬(proposal «shmuel-(amora)» detour usual ∧ reply rav companion detour) := by
  unfold proposal reply at *
  grind

theorem exceptionNeeded (companion : Prop) (detour : Prop) (usual : Prop) : reply rav companion detour → companion → (proposal «shmuel-(amora)» detour usual ↔ ¬usual) := by
  unfold proposal reply at *
  grind

end Talmud.NehardeaDetour
