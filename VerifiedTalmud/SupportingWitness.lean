import VerifiedTalmud.Catalog

namespace Talmud.SupportingWitness
open Catalog

/- SOURCE: Bava Batra 34a:3.
MODELING: Abaye contrasts supporting and adverse testimony. Assume the second witness joins the first on the same side and two suffice for the stated outcome. -/

def supportingWitness (p : Person) (supports : Prop) (count : Nat) (retains : Prop) := p=abaye ∧ (2≤count ∧ (retains ↔ supports))

theorem criterion (supports : Prop) (count : Nat) (retains : Prop) : supportingWitness abaye (¬supports) count (¬retains) ↔ supportingWitness abaye supports count retains := by
  unfold supportingWitness at *
  grind

theorem consequence (supports : Prop) (count : Nat) (retains : Prop) : ¬supportingWitness abaye supports count retains ∧ supportingWitness abaye supports (count+1) retains ↔ count=1 ∧ (retains ↔ supports) := by
  unfold supportingWitness at *
  grind

end Talmud.SupportingWitness
