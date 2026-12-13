import VerifiedTalmud.Catalog
/-! 18a:4. DISPUTE the waiting period counted from writing or delivery. MODELING use the same unit for all dates, including the waiting interval. -/
namespace Talmud.DeliveryClock
open Catalog

def elapsed (p : Person) (written delivered today interval : Nat) :=
  (if p = «rav» then delivered else written) + interval ≤ today

theorem divergence (w d t n : Nat) :
    elapsed «shmuel-(amora)» w d t n ∧ ¬ elapsed «rav» w d t n ↔ w+n ≤ t ∧ t < d+n := by
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  simp [elapsed,h]

theorem containment (w d t n : Nat) (h : w ≤ d) :
    elapsed «rav» w d t n → elapsed «shmuel-(amora)» w d t n := by
  have k : «shmuel-(amora)» ≠ «rav» := by decide
  simp [elapsed,k]
  omega

theorem onReceipt (w d : Nat) :
    elapsed «shmuel-(amora)» w d d 3 ∧ ¬ elapsed «rav» w d d 3 ↔ w+3 ≤ d := by
  rw [divergence]
  omega

end Talmud.DeliveryClock
