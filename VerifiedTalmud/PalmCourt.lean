import VerifiedTalmud.Catalog

namespace Talmud.PalmCourt
open Catalog
set_option autoImplicit false

def seclusion (p : Person) (m o v : Prop) := p=«rabbi-shimon-b-avshalom» ∧ (m ∧ ¬o ∧ ¬v)

theorem visible (m o : Prop) : ¬seclusion «rabbi-shimon-b-avshalom» m o True ∧ (seclusion «rabbi-shimon-b-avshalom» m o False ↔ m ∧ ¬o) := by
  unfold seclusion at *
  grind

theorem change (m o v : Prop) (x : seclusion «rabbi-shimon-b-avshalom» m o v) : m ∧ ¬seclusion «rabbi-shimon-b-avshalom» m True v ∧ ¬seclusion «rabbi-shimon-b-avshalom» m o True := by
  unfold seclusion at *
  grind

end Talmud.PalmCourt
