import VerifiedTalmud.Catalog

namespace Talmud.VineyardTwoSites
open Catalog

/- SOURCE: Eruvin 93a:7–9.
MODELING: Model the two schools' minimum widths in the Mishnah cited by Abaye in response to Rava. Use whole cubits and hold the allowance for working the vines fixed. These are reported thresholds rather than personal rulings. -/

def clearing (p : Person) (width : Nat) := p=abaye ∧ (16≤width ∧ ¬24≤width)

def margin (p : Person) (width : Nat) := p=abaye ∧ (12≤width ∧ ¬16≤width)

theorem extentOfTheDispute (width : Nat) : (clearing abaye width ∨ margin abaye width) ↔ 12≤width ∧ width≤23 := by
  unfold clearing margin at *
  grind

theorem changeOfSite (width : Nat) : 12≤width → width≤23 → (clearing abaye width ↔ ¬margin abaye width) ∧ (margin abaye width ↔ width≤15) := by
  unfold clearing margin at *
  grind

end Talmud.VineyardTwoSites
