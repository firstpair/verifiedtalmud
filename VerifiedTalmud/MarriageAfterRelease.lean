import VerifiedTalmud.Catalog

namespace Talmud.MarriageAfterRelease
open Catalog
set_option autoImplicit false

def effect (p : Person) (m i : Prop) := p=«rabi» ∧ ((i ↔ m))

theorem split (m i : Prop) (h : effect «rabi» m i) : (¬i ↔ ¬m) ∧ ¬(i ↔ ¬m) := by
  unfold effect at *
  grind

theorem change (m n i j : Prop) (h : effect «rabi» m i) (k : effect «rabi» n j) : (i ∧ ¬j) ↔ m ∧ ¬n := by
  unfold effect at *
  grind

end Talmud.MarriageAfterRelease
