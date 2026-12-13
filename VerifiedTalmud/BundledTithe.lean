import VerifiedTalmud.Catalog

namespace Talmud.BundledTithe
open Catalog
set_option autoImplicit false

def bundle (p : Person) (h f s b m t : Nat) := p=«rava» ∧ (t=h+f+s+b+m)

theorem implicitValue (h f s b m t : Nat) (x : bundle «rava» h f s b m t) : t-(h+f+s+b)=m ∧ (h+f+s+b<t ↔ 0<m) := by
  unfold bundle at *
  grind

theorem allocation (h f s b m t u v : Nat) (x : bundle «rava» h f s b m t) (y : bundle «rava» u f s b v t) : h+m=u+v ∧ (h<u ↔ v<m) := by
  unfold bundle at *
  grind

end Talmud.BundledTithe
