import VerifiedTalmud.Catalog

namespace Talmud.MyrtleSupply
open Catalog
set_option autoImplicit false

def supply (p : Person) (whole cut : Nat) :=
  3 ≤ whole + cut ∧ (p = «rabbi-tarfon» ∨ 1 ≤ whole)

theorem shortage (whole cut : Nat) :
    (supply «rabbi-tarfon» whole cut ∧ ¬supply «rabbi-yishmael-b-elisha» whole cut) ↔
    whole = 0 ∧ 3 ≤ cut := by
  simp [supply, show «rabbi-yishmael-b-elisha» ≠ «rabbi-tarfon» by decide]
  omega

theorem conversion (whole cut : Nat) :
    (supply «rabbi-yishmael-b-elisha» (whole+1) cut ∧
    ¬supply «rabbi-yishmael-b-elisha» whole (cut+1)) ↔ whole = 0 ∧ 2 ≤ cut := by
  simp [supply, show «rabbi-yishmael-b-elisha» ≠ «rabbi-tarfon» by decide]
  omega

end Talmud.MyrtleSupply
