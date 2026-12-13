import VerifiedTalmud.Catalog
/-! 71b:2. Only the proposed explanation by matters between spouses. Other bases for annulment are separate. -/
namespace Talmud.PersonalVow
open Catalog

def ground (view : Option Person) (between separateGround : Prop) :=
  separateGround ∨ (view = some «rav-huna» ∧ between)

theorem obstacle (b s : Prop) : ground (some «rav-huna») b s ∧ ¬ ground none b s ↔ b ∧ ¬ s := by
  simp [ground]
  grind

theorem independent (b : Prop) : ground (some «rav-huna») b True ↔ ground none b True := by
  simp [ground]

end Talmud.PersonalVow
