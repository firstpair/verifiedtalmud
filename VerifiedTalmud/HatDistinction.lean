import VerifiedTalmud.Catalog

namespace Talmud.HatDistinction
open Catalog

/- SOURCE: Eruvin 102b:2–4.
MODELING: The alternatives reconcile Sheisha’s permission with the prohibition using either brim length or secure fit. Treat these as independent variables. Measure length in subdivisions of a handbreadth. -/

def compatible (speaker : Person) (corrected snug : Prop) (span unit : Nat) :=
  speaker=«rav-shesha-b-rav-idi» ∧ ((corrected ∧ snug) ∨ (¬corrected ∧ span<unit))

theorem change (s : Prop) (n u : Nat) : (¬(compatible «rav-shesha-b-rav-idi» True s n u ↔ compatible «rav-shesha-b-rav-idi» False s n u)) ↔ (s ∧ u≤n) ∨ (¬s ∧ n<u) := by
  unfold compatible; grind

theorem counter (n u : Nat) : ∀ c : Prop, (compatible «rav-shesha-b-rav-idi» c True n u ∧ ¬compatible «rav-shesha-b-rav-idi» c False n u) ↔ c := by
  unfold compatible; grind

end Talmud.HatDistinction
