import VerifiedTalmud.Catalog

namespace Talmud.PalmReading
open Catalog
set_option autoImplicit false

def measure (questioner : Person) (towardArm : Bool) (palm fingers : Nat) :=
  if questioner = «rav-shimi-b-adda» ∧ towardArm = true then palm else fingers

theorem indistinguishable (p f : Nat) :
    (∀ b, measure «rav-shimi-b-adda» b p f = p) ↔ f=p := by
  simp [Bool.forall_bool,measure]

theorem diagnostic (p f : Nat) (h : p≠f) (b : Bool) :
    measure «rav-shimi-b-adda» b p f = p ↔ b = true := by
  cases b <;> simp [measure,Ne.symm h]

end Talmud.PalmReading
