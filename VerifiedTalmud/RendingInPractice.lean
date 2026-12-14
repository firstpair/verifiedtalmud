import VerifiedTalmud.Catalog

namespace Talmud.RendingInPractice
open Catalog
set_option autoImplicit false

def argument (p : Person) (e t n : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((e → t) ∧ (e → n))

theorem challenge (e t n : Prop) (x : argument «rabbi-shimon-b-lakish» e t n) (h : ¬t ∨ ¬n) : ¬e := by
  unfold argument at *
  grind

theorem reach (t n : Prop) : (argument «rabbi-shimon-b-lakish» True t n ↔ t ∧ n) ∧ argument «rabbi-shimon-b-lakish» False t n := by
  unfold argument at *
  grind

end Talmud.RendingInPractice
