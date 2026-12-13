import VerifiedTalmud.Catalog

namespace Talmud.TitheDignity
open Catalog
set_option autoImplicit false

def contrast (p : Person) (h r t : Prop) := p=«rabbi-yonah» ∧ ((r ↔ h) ∧ (t ↔ ¬r))

theorem inverse (h r t : Prop) (x : contrast «rabbi-yonah» h r t) : (t ↔ ¬h) ∧ ¬(r ∧ t) := by
  unfold contrast at *
  grind

theorem switch (h r t : Prop) (x : contrast «rabbi-yonah» h r t) : contrast «rabbi-yonah» (¬h) (¬r) (¬t) ∧ ¬contrast «rabbi-yonah» (¬h) r t := by
  unfold contrast at *
  grind

end Talmud.TitheDignity
