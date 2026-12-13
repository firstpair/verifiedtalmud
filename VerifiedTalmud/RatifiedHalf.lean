import VerifiedTalmud.Catalog

namespace Talmud.RatifiedHalf
open Catalog
set_option autoImplicit false

def recover (p : Person) (a : Prop) (h n : Nat) := (p=«rabi» ∧ ((a ∧ n=h) ∨ (¬a ∧ n=0))) ∨ p=«rabban-shimon-b-gamliel-(ii)» ∧ n=h

theorem dispute (a : Prop) (h x y : Nat) (x1 : recover «rabi» a h x) (y1 : recover «rabban-shimon-b-gamliel-(ii)» a h y) : x<y ↔ ¬a ∧ 0<h := by
  have distinct : «rabi» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold recover at *
  grind

theorem same (a : Prop) (h x y : Nat) (x1 : recover «rabi» a h x) (y1 : recover «rabban-shimon-b-gamliel-(ii)» a h y) (b : 0<h) : (x=y ↔ a) ∧ (y-x=h ↔ ¬a) := by
  have distinct : «rabi» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold recover at *
  grind

end Talmud.RatifiedHalf
