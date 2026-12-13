import VerifiedTalmud.Catalog

namespace Talmud.CornerOpening
open Catalog

/- SOURCE: Eruvin 94b:7–9.
MODELING: Model the proposed resolution about an open portico by counting actual walls out of four. Rav accepts four virtual sides, Shmuel needs at least one real wall. Test why the question about two open sides remains. -/

def closes (p : Person) (actual : Nat) := p=rav ∨ 1≤actual

theorem difference (a : Nat) : (closes rav a ∧ ¬closes «shmuel-(amora)» a) ↔ a=0 := by
  have h : «shmuel-(amora)» ≠ rav := by decide
  simp [closes,h] <;> omega

theorem house (missing : Nat) (_h : 1≤missing) (k : missing≤2) : closes «shmuel-(amora)» (4-missing) ∧ closes rav (4-missing) := by
  unfold closes; grind

end Talmud.CornerOpening
