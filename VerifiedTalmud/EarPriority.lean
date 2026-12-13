import VerifiedTalmud.Catalog

namespace Talmud.EarPriority
open Catalog
set_option autoImplicit false

def earlyTithe (p : Person) (e m h : Nat) (s : Prop) := p=«rabbi-shimon-b-lakish» ∧ (e<m ∧ m<h ∧ s)

theorem window (e h : Nat) (s : Prop) : (∃ m, earlyTithe «rabbi-shimon-b-lakish» e m h s) ↔ e+1<h ∧ s := by
  unfold earlyTithe at *
  grind

theorem order (e m h : Nat) (s : Prop) (x : earlyTithe «rabbi-shimon-b-lakish» e m h s) : ¬earlyTithe «rabbi-shimon-b-lakish» e h m s ∧ ¬earlyTithe «rabbi-shimon-b-lakish» e m h (¬s) := by
  unfold earlyTithe at *
  grind

end Talmud.EarPriority
