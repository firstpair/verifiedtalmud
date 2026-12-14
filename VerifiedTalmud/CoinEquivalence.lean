import VerifiedTalmud.Catalog

namespace Talmud.CoinEquivalence
open Catalog

/- SOURCE: Bekhorot 37b:18–21.
MODELING: Formalize Hisda’s objection conditionally on identifying the sela of the report with the coin measure in the comparison. Assume identical inclusive comparison conventions. Leave report provenance unresolved. -/

def objection (p : Person) (sela : Nat) (drill : Nat) (cutoff : Nat) := p=«rav-chisda» ∧ cutoff=sela ∧ sela=drill

theorem measurementCollapse (sela : Nat) (drill : Nat) (cutoff : Nat) (value : Nat) : objection «rav-chisda» sela drill cutoff → (cutoff≤value ↔ drill≤value) := by
  unfold objection at *
  grind

theorem conventionMatters (sela : Nat) (drill : Nat) (cutoff : Nat) (value : Nat) : objection «rav-chisda» sela drill cutoff → (cutoff≤value ∧ ¬drill<value ↔ value=sela) := by
  unfold objection at *
  grind

end Talmud.CoinEquivalence
