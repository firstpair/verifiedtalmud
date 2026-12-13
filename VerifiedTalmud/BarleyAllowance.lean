import VerifiedTalmud.Catalog

namespace Talmud.BarleyAllowance
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 5:9:1–2.
MODELING: Treat the barley alternative reported by Yose as Ishmael’s specific provision and compare it with a wheat-only benchmark. Count equal whole periods, no conversion between grains, and assign no period length. The southern locale explains the attribution without defining a geographical rule. -/

def enough (p : Person) (wheat barley n : Nat) :=
  2*n ≤ wheat ∨ (p = «rabbi-yishmael-b-elisha» ∧ 4*n ≤ barley)

theorem alternative (w b n : Nat) :
    (enough «rabbi-yishmael-b-elisha» w b n ∧ ¬2*n ≤ w) ↔ w < 2*n ∧ 4*n ≤ b := by
  unfold enough
  grind

theorem capacity (w b n : Nat) :
    enough «rabbi-yishmael-b-elisha» w b n ↔ n ≤ max (w / 2) (b / 4) := by
  simp [enough]
  <;> omega

theorem noPooling (n : Nat) (hn : 0 < n) :
    ∃ w b : Nat, 2*w+b = 4*n ∧ ¬ enough «rabbi-yishmael-b-elisha» w b n := by
  exact ⟨n,2*n,by simp [enough]; omega⟩

end Talmud.BarleyAllowance
