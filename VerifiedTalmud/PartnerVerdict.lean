import VerifiedTalmud.Catalog

namespace Talmud.PartnerVerdict
open Catalog
set_option autoImplicit false

def challenge (p : Person) (away stronger : Prop) :=
  p = «rav-huna» ∧ away ∧ stronger

theorem difference (a s : Prop) :
    (challenge «rav-huna» a s ∧ ¬challenge «rav-huna» a False) ↔ a ∧ s := by
  unfold challenge at *
  grind

theorem inTown (a : Prop) : (∀ s : Prop, ¬challenge «rav-huna» a s) ↔ ¬a := by
  constructor
  · intro h
    simpa [challenge] using h True
  · intro h s
    simp [challenge,h]

end Talmud.PartnerVerdict
