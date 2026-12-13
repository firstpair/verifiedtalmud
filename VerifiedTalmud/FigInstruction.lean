import VerifiedTalmud.Catalog

namespace Talmud.FigInstruction
open Catalog
set_option autoImplicit false

def figs (p : Person) (t a : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ (1<t ∧ t≤2 ∧ a≥t)

theorem threshold (t a : Nat) (x : figs «rabbi-shmuel-b-yitzhak» t a) : t=2 ∧ 2≤a ∧ ¬figs «rabbi-shmuel-b-yitzhak» t 1 := by
  unfold figs at *
  grind

theorem split (t a b : Nat) (x : figs «rabbi-shmuel-b-yitzhak» t (a+b)) : (¬figs «rabbi-shmuel-b-yitzhak» t a ∧ ¬figs «rabbi-shmuel-b-yitzhak» t b ↔ a=1 ∧ b=1) := by
  unfold figs at *
  grind

end Talmud.FigInstruction
