import VerifiedTalmud.Catalog

namespace Talmud.SurvivorShares
open Catalog
set_option autoImplicit false

def claim (p : Person) (v q : Nat) := (p=«rabbi-tarfon» ∧ q+q=v) ∨ (p=«rabbi-akiva» ∧ q=0)

theorem gap (v a b : Nat) (x : claim «rabbi-tarfon» v a) (y : claim «rabbi-akiva» v b) : a-b=v-a ∧ (b<a ↔ 0<v) := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold claim at *
  grind

theorem allocation (v q : Nat) (x : claim «rabbi-tarfon» v q ∨ claim «rabbi-akiva» v q) (h : v-q< v) : claim «rabbi-tarfon» v q ∧ v-q=q ∧ ¬claim «rabbi-akiva» v q := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold claim at *
  grind

end Talmud.SurvivorShares
