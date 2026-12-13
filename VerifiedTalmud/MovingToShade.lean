import VerifiedTalmud.Catalog

namespace Talmud.MovingToShade
open Catalog

/- SOURCE: Shabbat 123b:11–12.
MODELING: Rava distinguishes moving for use or space from mere protection. Hold permission to handle the particular tool for these purposes otherwise fixed. -/

def movingToShade (p : Person) (ordinary : Prop) (useTool : Prop) (needSpace : Prop) (protect : Prop) := p=rava ∧ (useTool ∨ needSpace ∨ (ordinary ∧ protect))

theorem criterion (useTool : Prop) (needSpace : Prop) (protect : Prop) : movingToShade rava True useTool needSpace protect ∧ ¬movingToShade rava False useTool needSpace protect ↔ protect ∧ ¬useTool ∧ ¬needSpace := by
  unfold movingToShade at *
  grind

theorem consequence (ordinary : Prop) (useTool : Prop) (needSpace : Prop) (protect : Prop) : movingToShade rava ordinary useTool needSpace protect ↔ movingToShade rava ordinary needSpace useTool protect := by
  unfold movingToShade at *
  grind

end Talmud.MovingToShade
