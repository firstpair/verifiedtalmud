import VerifiedTalmud.Catalog

namespace Talmud.FamiliarException
open Catalog
set_option autoImplicit false

def exception (p : Person) (h m : Prop) := p=«rav» ∧ (h ∧ m)

theorem identity (h m : Prop) (k : h → ¬m) : ¬exception «rav» h m := by
  unfold exception at *
  grind

theorem alternative (h m : Prop) (k : m) (x : ¬exception «rav» h m) : ¬h ∧ ¬(m → h) := by
  unfold exception at *
  grind

end Talmud.FamiliarException
