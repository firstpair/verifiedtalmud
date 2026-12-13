import VerifiedTalmud.Catalog

namespace Talmud.PalmRetraction
open Catalog

/- SOURCE: Bava Metzia 66b:17–19.
MODELING: Distinguish prospective retraction over fruit sold before it exists from repayment for fruit already consumed. Under Nahman the latter turns on the contrast between a sale and a loan. -/

def retract (p : Person) (grown : Prop) := p=«rav-nachman-b-yaakov» ∨ ¬grown
def recover (p : Person) (loan : Bool) (value : Nat) := if p=«rav-nachman-b-yaakov» then (if loan then value else 0) else 0

theorem gap (g : Prop) : (retract «rav-nachman-b-yaakov» g ∧ ¬retract «rav-huna» g) ↔ g := by
  have h : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold retract; grind

theorem separate (n : Nat) : (retract «rav-nachman-b-yaakov» True ∧ recover «rav-nachman-b-yaakov» false n < recover «rav-nachman-b-yaakov» true n) ↔ 0<n := by
  simp [retract,recover]

end Talmud.PalmRetraction
