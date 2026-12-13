import VerifiedTalmud.Catalog

namespace Talmud.GroundedMillstone
open Catalog

/- SOURCE: Bava Batra 66b:4–5.
MODELING: In Yosef’s unresolved question about rain on a millstone, the extension to seeds is tested only if the surface does not count as ground and the rain was wanted. -/

def groundedMillstone (p : Person) (ground : Prop) (wanted : Prop) (transfer : Prop) := p=«rav-yosef-b-chiyya» ∧ (¬ground ∧ wanted ∧ transfer)

theorem criterion (ground : Prop) (wanted : Prop) : groundedMillstone «rav-yosef-b-chiyya» ground wanted True ∧ ¬groundedMillstone «rav-yosef-b-chiyya» ground wanted False ↔ ¬ground ∧ wanted := by
  unfold groundedMillstone at *
  grind

theorem consequence (ground : Prop) (wanted : Prop) : ¬groundedMillstone «rav-yosef-b-chiyya» ground wanted True ∧ ¬groundedMillstone «rav-yosef-b-chiyya» ground wanted False ↔ ground ∨ ¬wanted := by
  unfold groundedMillstone at *
  grind

end Talmud.GroundedMillstone
