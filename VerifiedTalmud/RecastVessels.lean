import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 16a:1-4. The Gemara distinguishes restoration of earlier metal impurity from new susceptibility of recast glass.
MODEL: Use receptacles only, without an intervening purification. Compare prior impurity with a fresh qualifying exposure.
-/
namespace Talmud.RecastVessels
open Catalog

def impure (metal old fresh : Prop) := fresh ∨ metal ∧ old

theorem criterion (o f : Prop) :
    impure True o f ∧ ¬impure False o f ↔ o ∧ ¬f := by
  simp [impure] at * <;> grind

theorem boundary (m o f : Prop) :
    (impure m o f ↔ impure m (¬o) f) ↔ ¬m ∨ f := by
  simp [impure] at * <;> grind

end Talmud.RecastVessels
