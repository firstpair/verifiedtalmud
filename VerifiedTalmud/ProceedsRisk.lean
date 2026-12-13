import VerifiedTalmud.Catalog

namespace Talmud.ProceedsRisk
open Catalog

/- SOURCE: Bava Metzia 28b:13–14.
MODELING: Restrict to sale proceeds where the living find does not pay its way. Track ordinary loss of the money and permission to use it, independently of whether the finder actually uses it. No other liability grounds modeled. -/

def tarfon (p : Person) (income : Nat) (food : Nat) (loss : Nat) (due : Nat) (mayUse : Prop) := p=«rabbi-tarfon» ∧ income<food ∧ mayUse ∧ due=loss

def akiva (p : Person) (income : Nat) (food : Nat) (due : Nat) (mayUse : Prop) := p=Person.akiva ∧ income<food ∧ ¬mayUse ∧ due=0

theorem identifyingPermission (income : Nat) (food : Nat) (loss : Nat) (due : Nat) (mayUse : Prop) : (tarfon «rabbi-tarfon» income food loss due mayUse ∨ akiva Person.akiva income food due mayUse) → 0<loss → (mayUse ↔ due>0) := by
  unfold tarfon akiva at *
  grind

theorem uninformativeAmount (income : Nat) (food : Nat) (loss : Nat) (due : Nat) : tarfon «rabbi-tarfon» income food loss due True ∧ akiva Person.akiva income food due False ↔ income<food ∧ loss=0 ∧ due=0 := by
  unfold tarfon akiva at *
  grind

end Talmud.ProceedsRisk
