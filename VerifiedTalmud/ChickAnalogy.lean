import VerifiedTalmud.Catalog

namespace Talmud.ChickAnalogy
open Catalog

/- SOURCE: Temurah 31a:4–7.
MODELING: Rav Huna’s proposed agreement and Abaye’s cited baraita concern the chick. Both leave the same dispute over worms. Encode stringency in each domain separately. The analogy between them is under test. -/

def strict (reading : Person) (eliezer chick : Prop) :=
  (chick ∧ reading=«rav-huna») ∨ (¬chick ∧ eliezer)

theorem contrast (e c : Prop) : (strict «rav-huna» e c ∧ ¬strict abaye e c) ↔ c := by
  have h : «rav-huna» ≠ abaye := by decide
  unfold strict
  grind

theorem insufficient : ∀ e : Prop, (strict «rav-huna» e False ↔ strict abaye e False) ∧ strict «rav-huna» e True ∧ ¬strict abaye e True := by
  have h : «rav-huna» ≠ abaye := by decide
  unfold strict
  grind

end Talmud.ChickAnalogy
