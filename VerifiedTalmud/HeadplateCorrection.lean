import VerifiedTalmud.Catalog
/-! 63b:14–19. Map each legal category to the textual warrant assigned by the corrected report and Rava. Distinguish a report about an ornament from the question about the arrangement of the inscription. -/
namespace Talmud.HeadplateCorrection
open Catalog

inductive Category where | woven | ornament | mixed deriving DecidableEq
inductive Verse where | garment | plate | implement deriving DecidableEq
open Category Verse
def cites (p : Person) (c : Category) (v : Verse) :=
  ((p = «rav-dimi» ∨ p = «rava») ∧ ((c = woven ∧ v = garment) ∨ (c = ornament ∧ v = plate))) ∨
  (p = «rava» ∧ c = mixed ∧ v = implement)

theorem addition (c : Category) (v : Verse) :
    cites «rava» c v ∧ ¬ cites «rav-dimi» c v ↔ c = mixed ∧ v = implement := by
  cases c <;> cases v <;> unfold cites <;> decide

theorem originalCorrected (c : Category) :
    cites «rav-dimi» c plate ↔ c = ornament := by
  cases c <;> unfold cites <;> decide

theorem uniqueSource (c d : Category) (v : Verse) (a : cites «rava» c v) (b : cites «rava» d v) : c = d := by
  unfold cites at *
  grind

end Talmud.HeadplateCorrection
