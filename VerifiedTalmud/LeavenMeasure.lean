import VerifiedTalmud.Catalog

namespace Talmud.LeavenMeasure
open Catalog
set_option autoImplicit false

def measure (p : Person) (f v m t : Nat) := p=«rav-chisda» ∧ (v+m=t ∧ f≤t)

theorem surplus (f v m t : Nat) (h : measure «rav-chisda» f v m t) : (t<f+m ↔ v<f) ∧ (f+m<t ↔ f<v) := by
  unfold measure at *
  grind

theorem sensitivity (f v m t n w : Nat) (x : measure «rav-chisda» f v m t) (y : measure «rav-chisda» f w n t) (z : v≤w) : (f+m)-(f+n)=w-v := by
  unfold measure at *
  grind

end Talmud.LeavenMeasure
