import VerifiedTalmud.Catalog

namespace Talmud.SabbathJudgment
open Catalog
set_option autoImplicit false

def court (p : Person) (s c j : Prop) := p=«rabbi-yannai» ∧ ((s → ¬c) ∧ (j → c))

theorem block (s c j : Prop) (x : court «rabbi-yannai» s c j) (y : s) : ¬j ∧ ¬c := by
  unfold court at *
  grind

theorem reschedule (c s j : Prop) (x : court «rabbi-yannai» s c j) (y : j) : ¬court «rabbi-yannai» True c j ∧ court «rabbi-yannai» False c j ∧ ¬s := by
  unfold court at *
  grind

end Talmud.SabbathJudgment
