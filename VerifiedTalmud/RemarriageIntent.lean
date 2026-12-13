import VerifiedTalmud.Catalog

namespace Talmud.RemarriageIntent
open Catalog
set_option autoImplicit false

def testimony (p : Person) (t a : Prop) := (p=«shmuel-(amora)» ∨ p=«rabbi-shimon-b-lakish») ∧ t ∧ ¬a

theorem purpose (t a : Prop) (h : testimony «shmuel-(amora)» t a) : testimony «rabbi-shimon-b-lakish» t a ∧ ¬testimony «rabbi-shimon-b-lakish» t True := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold testimony at *
  grind

theorem disputed (t a : Prop) (x : t) : (¬testimony «shmuel-(amora)» t a ∧ ¬testimony «rabbi-shimon-b-lakish» t a) ↔ a := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold testimony at *
  grind

end Talmud.RemarriageIntent
