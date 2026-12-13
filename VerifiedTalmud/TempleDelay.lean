import VerifiedTalmud.Catalog

namespace Talmud.TempleDelay
open Catalog
set_option autoImplicit false

def remove (p : Person) (inner restCourt : Prop) :=
  (p = «rabbi-shimon-b-nannas» ∧ inner) ∨ (p = «rabbi-akiva» ∧ (inner ∨ restCourt))

theorem gap (i c : Prop) :
    (remove «rabbi-akiva» i c ∧ ¬remove «rabbi-shimon-b-nannas» i c) ↔ c ∧ ¬i := by
  have h : «rabbi-akiva» ≠ «rabbi-shimon-b-nannas» := by decide
  unfold remove
  grind

def preferred (p : Person) (delayA delayB addedA addedB : Nat) :=
  (p = «rabbi-yohanan-b-berokah» ∧ delayA < delayB) ∨ (p = «rabbi-yehudah-b-ilai» ∧ addedA < addedB)

theorem tradeoff (d e i j : Nat) :
    (preferred «rabbi-yohanan-b-berokah» d e i j ∧ preferred «rabbi-yehudah-b-ilai» e d j i) ↔ d < e ∧ j < i := by
  simp [preferred, show «rabbi-yehudah-b-ilai» ≠ «rabbi-yohanan-b-berokah» by decide, show «rabbi-yohanan-b-berokah» ≠ «rabbi-yehudah-b-ilai» by decide]

end Talmud.TempleDelay
