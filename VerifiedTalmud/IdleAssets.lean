import VerifiedTalmud.Catalog

namespace Talmud.IdleAssets
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 9:3:1–2.
MODELING: Compare the contracted field with idle money in Isaac’s inference. Use a common estimate and hold contractual recovery fixed. Leave ship and shop open. -/

def paid (p : Person) (field : Bool) (estimate : Nat) := if p=«rabbi-yitzhak» ∧ field=true then estimate else 0

theorem gap (n : Nat) : paid «rabbi-yitzhak» true n≠paid «rabbi-yitzhak» false n ↔ n>0 := by
  simp [paid] <;> omega

theorem add (a b : Nat) : paid «rabbi-yitzhak» true (a+b)=paid «rabbi-yitzhak» true a+paid «rabbi-yitzhak» true b := by
  simp [paid]

end Talmud.IdleAssets
