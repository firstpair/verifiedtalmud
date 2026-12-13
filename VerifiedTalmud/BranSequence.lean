import VerifiedTalmud.Catalog

namespace Talmud.BranSequence
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:6:1–2.
MODELING: Yose’s reported distinction between adding hot water to flour and the reverse contrasts with the treatment of both bran orders alike. Test whether the first term applies for flour or either order qualifies for bran. -/

def branSequence (p : Person) (bran : Prop) (waterLast : Prop) := p=«rabbi-yose-b-chalafta» ∧ (bran ∨ waterLast)

theorem criterion (bran : Prop) (waterLast : Prop) : (branSequence «rabbi-yose-b-chalafta» bran waterLast ↔ branSequence «rabbi-yose-b-chalafta» bran (¬waterLast)) ↔ bran := by
  unfold branSequence at *
  grind

theorem consequence (waterLast : Prop) : branSequence «rabbi-yose-b-chalafta» True waterLast ∧ ¬branSequence «rabbi-yose-b-chalafta» False waterLast ↔ ¬waterLast := by
  unfold branSequence at *
  grind

end Talmud.BranSequence
