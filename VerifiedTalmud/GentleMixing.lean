import VerifiedTalmud.Catalog

namespace Talmud.GentleMixing
open Catalog
set_option autoImplicit false

def allowed (c b g : Prop) := ((c → ¬b) ∧ (¬c → ¬g))

theorem uniform (b g : Prop) : (allowed True b g ∧ allowed False b g) ↔ ¬b ∧ ¬g := by
  unfold allowed at *
  grind

theorem difference (b g : Prop) : (¬(allowed True b g ↔ allowed False b g)) ↔ (b ↔ ¬g) := by
  unfold allowed at *
  grind

end Talmud.GentleMixing
