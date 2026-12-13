import VerifiedTalmud.Catalog

namespace Talmud.HighPlacePeriods
open Catalog
set_option autoImplicit false

def status (c o n k : Prop) := ((c ∨ o) ∧ (n ↔ o) ∧ (k ↔ c ∧ o))

theorem reverse (c o n k : Prop) (x : status c o n k) : status o c n k ↔ k := by
  unfold status at *
  grind

theorem recover (c o n k : Prop) (x : status c o n k) : (c ↔ ¬n ∨ k) ∧ (k → n) := by
  unfold status at *
  grind

def future (p : Person) (s : Prop) (t a : Nat) := p=«shimon-bar-yochai» ∧ (s ∧ t<a)

theorem premature (t a : Nat) : (future «shimon-bar-yochai» True t a ∧ ¬future «shimon-bar-yochai» False t a) ↔ t<a := by
  unfold future at *
  grind

theorem interval (t a k : Nat) (x : future «shimon-bar-yochai» True t a) : future «shimon-bar-yochai» True (t+k) a ↔ k<a-t := by
  unfold future at *
  grind

end Talmud.HighPlacePeriods
