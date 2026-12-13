import VerifiedTalmud.Catalog

namespace Talmud.ThreePermits
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 7:3:2.
MODELING: Count only the three mentioned issues as possible court agreements with Judah the Prince. Keep the specific patriarch unindexed and test the proposed title using the dissent report. -/

def counted (other : Nat) (shared : Nat) (agreed : Prop) := other≤2 ∧ ((agreed ∧ shared=other+1) ∨ (¬agreed ∧ shared=other))

theorem courtTitle (other : Nat) (shared : Nat) (agreed : Prop) : counted other shared agreed → (3≤shared ↔ agreed ∧ other=2) := by
  unfold counted at *
  grind

theorem shortfallOnDissent (other : Nat) (shared : Nat) (agreed : Prop) : counted other shared agreed → ¬agreed → (3-shared=1 ↔ other=2) := by
  unfold counted at *
  grind

end Talmud.ThreePermits
