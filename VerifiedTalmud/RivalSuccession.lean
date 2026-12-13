import VerifiedTalmud.Catalog

namespace Talmud.RivalSuccession
open Catalog
set_option autoImplicit false

def link (e d : Nat) := (d<e)

theorem cut (e d k : Nat) (x : link e d) : ¬link e (d+k) ↔ e-d≤k := by
  unfold link at *
  grind

theorem chain (e d f : Nat) (x : link e d) (y : link f d) : link (min e f) d ∧ ¬link e (max e f) := by
  unfold link at *
  grind

def priority (p : Person) (m d w : Nat) := p=«shimon-bar-yochai» ∧ (m<d ∧ m<w)

theorem opening (m d w : Nat) (x : priority «shimon-bar-yochai» m d w) : d≠0 ∧ w≠0 := by
  unfold priority at *
  grind

theorem alternative (m d w : Nat) (x : priority «shimon-bar-yochai» m d w) : ¬priority «shimon-bar-yochai» d m w ∧ m<min d w := by
  unfold priority at *
  grind

end Talmud.RivalSuccession
