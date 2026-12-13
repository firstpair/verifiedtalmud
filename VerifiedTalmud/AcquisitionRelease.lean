import VerifiedTalmud.Catalog

namespace Talmud.AcquisitionRelease
open Catalog
set_option autoImplicit false

def deed (p : Person) (n t : Nat) (f : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((f ↔ n≤t))

theorem persistence (n t u : Nat) (f g : Prop) (h : deed «rav-nahman-b-yitzhak» n t f) (k : deed «rav-nahman-b-yitzhak» n u g) (z : t≤u) : f → g := by
  unfold deed at *
  grind

theorem boundary (n t : Nat) (f g : Prop) (h : deed «rav-nahman-b-yitzhak» n t f) (k : deed «rav-nahman-b-yitzhak» n (t+1) g) : (¬f ∧ g) ↔ n=t+1 := by
  unfold deed at *
  grind

end Talmud.AcquisitionRelease
