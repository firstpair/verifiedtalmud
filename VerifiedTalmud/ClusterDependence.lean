import VerifiedTalmud.Catalog

namespace Talmud.ClusterDependence
open Catalog
set_option autoImplicit false

def vine (p : Person) (c l : Prop) := p=«rabbi-shimon-b-lakish» ∧ (c → l)

theorem indispensable (c l : Prop) (x : vine «rabbi-shimon-b-lakish» c l) (h : ¬l) : ¬c ∧ ¬vine «rabbi-shimon-b-lakish» True l := by
  unfold vine at *
  grind

theorem asymmetry (l : Prop) : (vine «rabbi-shimon-b-lakish» True l ∧ vine «rabbi-shimon-b-lakish» False l) ↔ l := by
  unfold vine at *
  grind

end Talmud.ClusterDependence
