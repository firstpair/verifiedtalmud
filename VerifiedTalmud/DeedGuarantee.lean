import VerifiedTalmud.Catalog

namespace Talmud.DeedGuarantee
open Catalog

/- SOURCE: Bava Batra 47b:4–5.
MODELING: Compare Rav's sufficiency of a deed with Samuel's necessary guarantee for this sale. Do not infer that the guarantee alone is enough. -/

def first (p : Person) (deed : Prop) (acquired : Prop) := p=rav ∧ (deed → acquired)

def second (p : Person) (security : Prop) (acquired : Prop) := p=«shmuel-(amora)» ∧ (acquired → security)

theorem incompatibleAssignment (deed : Prop) (security : Prop) (acquired : Prop) : deed → ¬security → ¬(first rav deed acquired ∧ second «shmuel-(amora)» security acquired) := by
  unfold first second at *
  grind

theorem jointModel (deed : Prop) (security : Prop) : (deed → security) → first rav deed deed ∧ second «shmuel-(amora)» security deed := by
  unfold first second at *
  grind

end Talmud.DeedGuarantee
