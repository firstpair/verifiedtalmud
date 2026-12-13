import VerifiedTalmud.Catalog

namespace Talmud.DurationAndStatus
open Catalog

/- SOURCE: Niddah 38a:2–4.
MODELING: Test Levi’s reply to Meir’s examples of forty or fifty days. Partition those days according to the two classes in the argument. These are textual classifications only. -/

def duration (p : Person) (days : Nat) := p=«rabbi-meir» ∧ (days=40 ∨ days=50)

def reply (days : Nat) (niddah : Nat) (ziva : Nat) (pure : Nat) := days=niddah+ziva ∧ pure=ziva

theorem totalPurity (days : Nat) (niddah : Nat) (ziva : Nat) (pure : Nat) : duration «rabbi-meir» days → reply days niddah ziva pure → (pure=days ↔ niddah=0) := by
  unfold duration reply at *
  grind

theorem sameCount (pure : Nat) (a b : Nat) : reply 40 a pure pure → reply 50 b pure pure → b=a+10 := by
  unfold reply at *
  grind

end Talmud.DurationAndStatus
