import VerifiedTalmud.Catalog

namespace Talmud.PartialEntry
open Catalog

/- SOURCE: Zevachim 32b:3.
MODELING: Ulla transmits Lakish’s analogy from partial contact to partial entry. Compare any positive portion to full entry, assuming a nonzero whole in integer units. -/

def partialEntry (p : Person) (part : Nat) (whole : Nat) := p=«rabbi-shimon-b-lakish» ∧ (0<part ∧ part≤whole)

theorem criterion (part : Nat) (whole : Nat) : partialEntry «rabbi-shimon-b-lakish» part whole ∧ part≠whole ↔ 0<part ∧ part<whole := by
  unfold partialEntry at *
  grind

theorem consequence (whole : Nat) : partialEntry «rabbi-shimon-b-lakish» 1 whole ∧ 1≠whole ↔ 1<whole := by
  unfold partialEntry at *
  grind

end Talmud.PartialEntry
