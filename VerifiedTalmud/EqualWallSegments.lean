import VerifiedTalmud.Catalog

namespace Talmud.EqualWallSegments
open Catalog

/- SOURCE: Eruvin 16b:5–7.
MODELING: Compare the baraita's strict majority wording with Pappa's allowance for equality as inferred from the Mishnah. -/

def strictRule (standing : Nat) (breaches : Nat) := breaches<standing

def lenient (p : Person) (standing : Nat) (breaches : Nat) := p=«rav-pappa» ∧ breaches≤standing

theorem preciseDifference (standing : Nat) (breaches : Nat) : lenient «rav-pappa» standing breaches ∧ ¬strictRule standing breaches ↔ standing=breaches := by
  unfold strictRule lenient at *
  grind

theorem smallestChange (standing : Nat) (breaches : Nat) : lenient «rav-pappa» standing breaches → ¬strictRule standing breaches → ∀ n : Nat, 0<n → n≤breaches → strictRule (standing+n) (breaches-n) := by
  unfold strictRule lenient at *
  grind

end Talmud.EqualWallSegments
