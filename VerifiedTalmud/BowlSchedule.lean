import VerifiedTalmud.Catalog

namespace Talmud.BowlSchedule
open Catalog
set_option autoImplicit false

def schedule (p : Person) (m b t : Nat) := m=12 ∧ (p=«rabbi-akiva» ∧ b=10 ∧ t=13 ∨ p=«rabbi-yishmael-b-elisha» ∧ b=14 ∧ t=15)

theorem delay (m b t c u : Nat) (x : schedule «rabbi-akiva» m b t) (y : schedule «rabbi-yishmael-b-elisha» m c u) : u=t+2 ∧ c=b+4 := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold schedule at *
  grind

theorem last (m b t : Nat) (x : schedule «rabbi-akiva» m b t ∨ schedule «rabbi-yishmael-b-elisha» m b t) : t=max m b+1 ∧ (b<m ↔ t=13) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold schedule at *
  grind

end Talmud.BowlSchedule
