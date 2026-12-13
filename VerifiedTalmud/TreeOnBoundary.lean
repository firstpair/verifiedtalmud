import VerifiedTalmud.Catalog

namespace Talmud.TreeOnBoundary
open Catalog

/- SOURCE: Bava Batra 83a:12.
MODELING: Keep Pappa's borderline third tree unresolved. Vary the number of undisputed interior trees to test why qualification of the single candidate matters. -/

def group (p : Person) (interior : Nat) (qualifies : Prop) := p=«rav-pappa» ∧ (interior≥3 ∨ (qualifies ∧ interior≥2))

theorem pivotalCount (interior : Nat) : ¬(group «rav-pappa» interior True ↔ group «rav-pappa» interior False) ↔ interior=2 := by
  unfold group at *
  grind

theorem replacingADoubtfulTree (interior : Nat) : group «rav-pappa» interior True ↔ group «rav-pappa» (interior+1) False := by
  unfold group at *
  grind

end Talmud.TreeOnBoundary
