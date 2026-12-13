import VerifiedTalmud.Catalog

namespace Talmud.ReportTransmission
open Catalog
set_option autoImplicit false

def transmission (p : Person) (a b : Nat) (d : Prop) := p=«judah-the-son-of-converts» ∧ (a<b ∧ (d → a+1=b))

theorem path (a b : Nat) (x : transmission «judah-the-son-of-converts» a b False) (y : a+1<b) : ¬transmission «judah-the-son-of-converts» a b True ∧ 2≤b-a := by
  unfold transmission at *
  grind

theorem limits (a : Nat) : transmission «judah-the-son-of-converts» a (a+1) True ∧ transmission «judah-the-son-of-converts» a (a+2) False := by
  unfold transmission at *
  grind

end Talmud.ReportTransmission
