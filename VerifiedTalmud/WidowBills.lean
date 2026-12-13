import VerifiedTalmud.Catalog

namespace Talmud.WidowBills
open Catalog
set_option autoImplicit false

def estate (p : Person) (f : Prop) (c x : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (f → x=0) ∧ (¬f → x=c)

theorem identify (f : Prop) (c x : Nat) (h : estate «rabban-shimon-b-gamliel-(ii)» f c x) (a : 0<c) : (x=0 ↔ f) ∧ (x=c ↔ ¬f) := by
  unfold estate at *
  grind

theorem change (c x y : Nat) (h : estate «rabban-shimon-b-gamliel-(ii)» False c x) (k : estate «rabban-shimon-b-gamliel-(ii)» True c y) : x-y=c ∧ y≤x := by
  unfold estate at *
  grind

end Talmud.WidowBills
