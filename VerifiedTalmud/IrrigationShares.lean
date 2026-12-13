import VerifiedTalmud.Catalog

namespace Talmud.IrrigationShares
open Catalog
set_option autoImplicit false

def divide (p : Person) (a b d : Nat) := p=«rav-nachman-b-yaakov» ∧ d≤a ∧ d≤b

theorem necessary (a b d : Nat) (x : divide «rav-nachman-b-yaakov» a b d) : 2*d≤a+b ∧ (a+b=2*d → a=b) := by
  unfold divide at *
  grind

theorem construct (t d : Nat) : (∃ a b, a+b=t ∧ divide «rav-nachman-b-yaakov» a b d) ↔ 2*d≤t := by
  constructor
  · rintro ⟨a,b,h,x⟩
    rw [← h]
    exact (necessary a b d x).1
  · intro h
    exact ⟨d,t-d,by omega,rfl,by omega,by omega⟩

end Talmud.IrrigationShares
