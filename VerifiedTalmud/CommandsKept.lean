import VerifiedTalmud.Catalog

namespace Talmud.CommandsKept
open Catalog

/- SOURCE: Chullin 92a:21.
MODELING: Use Ulla's commandments, not Yehuda's count of people, and partition by observance. -/

def account (p : Person) (accepted : Nat) (kept : Nat) (missed : Nat) := p=«ulla» ∧ accepted=30 ∧ kept=3 ∧ accepted=kept+missed

theorem proportion (accepted : Nat) (kept : Nat) (missed : Nat) : account «ulla» accepted kept missed → missed=9*kept := by
  unfold account at *
  grind

theorem reachingParity (accepted : Nat) (kept : Nat) (missed : Nat) : account «ulla» accepted kept missed → ∀ n : Nat, (missed≤kept+2*n ↔ 12≤n) := by
  unfold account at *
  grind

end Talmud.CommandsKept
