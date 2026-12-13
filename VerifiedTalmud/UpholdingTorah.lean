import VerifiedTalmud.Catalog

namespace Talmud.UpholdingTorah
open Catalog
set_option autoImplicit false

def joint (p : Person) (r h c : Prop) := p=«shimon-b-chalafta» ∧ ((r → h) ∧ (r → c))

theorem scope (r h c : Prop) (x : r) (y : c) : ¬ joint «shimon-b-chalafta» r h c ↔ ¬h := by
  unfold joint at *
  grind

theorem witness (r h c : Prop) (x : c) (y : ¬h) : (joint «shimon-b-chalafta» r h c ↔ ¬r) ∧ (r → c) := by
  unfold joint at *
  grind

end Talmud.UpholdingTorah
