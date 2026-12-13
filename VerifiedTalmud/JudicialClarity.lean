import VerifiedTalmud.Catalog
/-! 7b:2. PARALLEL Two scriptural comparisons for judicial certainty with alternative attributions of the first. -/
namespace Talmud.JudicialClarity
open Catalog

inductive Image where | dawn | sister deriving DecidableEq
def cited (p : Person) (i : Image) :=
  match i with
  | .dawn => p = «rabbi-yoshiah» ∨ p = «rav-nahman-b-yitzhak»
  | .sister => p = «rabbi-yonatan»
def pronounce (p : Person) (dawn sister : Prop) :=
  (cited p .dawn ∧ dawn) ∨ (cited p .sister ∧ sister)

theorem variant (a b : Prop) :
    pronounce «rabbi-yoshiah» a b ↔ pronounce «rav-nahman-b-yitzhak» a b := by
  simp [pronounce,cited,show «rabbi-yoshiah» ≠ «rabbi-yonatan» by decide,show «rav-nahman-b-yitzhak» ≠ «rabbi-yonatan» by decide]

theorem agree (a b : Prop) :
    (pronounce «rabbi-yoshiah» a b ↔ pronounce «rabbi-yonatan» a b) ↔ (a ↔ b) := by
  simp [pronounce,cited,show «rabbi-yoshiah» ≠ «rabbi-yonatan» by decide,
    show «rabbi-yonatan» ≠ «rabbi-yoshiah» by decide,show «rabbi-yonatan» ≠ «rav-nahman-b-yitzhak» by decide]

end Talmud.JudicialClarity
