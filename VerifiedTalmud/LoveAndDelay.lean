import VerifiedTalmud.Catalog

namespace Talmud.LoveAndDelay
open Catalog

/- SOURCE: Menachot 65b:1.
MODELING: Test the interlocutor's rhetorical assumption that love by Moses precludes delay. No claim about his motives. -/

def delay (p : Person) (years : Nat) := p=«moses» ∧ years=40

def premise (years : Nat) (love : Prop) := love → years=0

theorem implicitCost (years : Nat) (love : Prop) : delay «moses» years → premise years love → ¬love := by
  unfold delay premise at *
  grind

theorem allowingExceptions (years : Nat) (love : Prop) : delay «moses» years → love → ∀ n : Nat, ((love → years≤n) ↔ 40≤n) := by
  unfold delay at *
  grind

end Talmud.LoveAndDelay
