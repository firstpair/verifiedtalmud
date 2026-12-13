import VerifiedTalmud.Catalog

namespace Talmud.SmokeRaiserPriority
open Catalog

/- SOURCE: Yoma 53a:10–11.
MODELING: Formalize the priority objection conditionally. If needing a supplementary proof means the root is weaker, compare it with the stated report that the root reaches the required extent. No score is assigned by the text. -/

def priority (p : Person) (leaf : Nat) (root : Nat) := p=«rav-yosef-b-chiyya» ∧ root<leaf

def rootReport (p : Person) (root : Nat) (minimum : Nat) := p=abaye ∧ minimum≤root

theorem jointPossibility (leaf : Nat) (root : Nat) (minimum : Nat) : priority «rav-yosef-b-chiyya» leaf root → rootReport abaye root minimum → minimum<leaf := by
  unfold priority rootReport at *
  grind

theorem missingPremise (leaf : Nat) (root : Nat) (minimum : Nat) : leaf≤minimum → rootReport abaye root minimum → ¬priority «rav-yosef-b-chiyya» leaf root := by
  unfold priority rootReport at *
  grind

end Talmud.SmokeRaiserPriority
