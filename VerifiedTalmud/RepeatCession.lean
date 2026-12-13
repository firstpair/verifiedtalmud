import VerifiedTalmud.Catalog

namespace Talmud.RepeatCession
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:3:1–2.
MODELING: Count successive effective transfers between two sides of one courtyard. Allow the first either way, then compare repeated cession under Rav and Samuel. -/

def allowed (p : Person) (n : Nat) :=
 (p=rav ∧ (0<n)) ∨ (p=«shmuel-(amora)» ∧ (n=1))

theorem contrast (n : Nat) : allowed rav n ∧ ¬allowed «shmuel-(amora)» n ↔ 2≤n := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold allowed; grind

theorem intersection (n : Nat) : (allowed rav (n+1) ∧ allowed «shmuel-(amora)» (n+1)) ↔ n=0 := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold allowed; grind

end Talmud.RepeatCession
