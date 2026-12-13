import VerifiedTalmud.Catalog

namespace Talmud.GateLocations
open Catalog

/- SOURCE: Eruvin 101a:11–15.
MODELING: Use the two reconstructions of the market example from the English explanation. Under Pappa the challenge concerns the public domain after the breaches. Under Rava the reply concerns the intermediate domain of the garden clause. Ignore the merchants’ occupation. -/

def applicable (reading : Person) (breached garden : Prop) :=
  (reading=«rav-pappa» ∧ breached ∧ ¬garden) ∨
  (reading=rava ∧ ¬breached ∧ garden)

theorem either (b g : Prop) : (applicable «rav-pappa» b g ∨ applicable rava b g) ↔ ¬(b ↔ g) := by
  have h : «rav-pappa» ≠ rava := by decide
  unfold applicable; grind

theorem twice : applicable «rav-pappa» True False ∧ applicable rava False True ∧ ¬applicable «rav-pappa» True True ∧ ¬applicable rava True True := by
  unfold applicable; decide

end Talmud.GateLocations
