import VerifiedTalmud.Catalog

namespace Talmud.WildernessGift
open Catalog
set_option autoImplicit false

def retention (p : Person) (h r : Prop) := p=«rav-matenah» ∧ ((h → r) ∧ (¬h → ¬r))

theorem converse (h r : Prop) (x : retention «rav-matenah» h r) : (r → h) ∧ (¬r → ¬h) := by
  unfold retention at *
  grind

theorem weaken (h r : Prop) : ((h → r) ∧ ¬retention «rav-matenah» h r) ↔ ¬h ∧ r := by
  unfold retention at *
  grind

end Talmud.WildernessGift
