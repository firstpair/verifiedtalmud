import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 4a:10. Rav Nahman bar Yitzhak answers from the ordering of key delivery and the onset of the fourteenth.
MODEL: Times are strictly ordered. The flag identifies the tenant rather than landlord as the one to search. Ignore exact coincidence.
-/
namespace Talmud.KeyDeliveryBoundary
open Catalog

def test (v : Person) (t : Prop) (k f : Nat) := v=«rav-nahman-b-yitzhak» ∧ ((t ∧ k<f ∨ ¬t ∧ f<k))

theorem criterion (k f : Nat) :
    (test «rav-nahman-b-yitzhak» True k f ∨ test «rav-nahman-b-yitzhak» False k f) ↔ k≠f := by
  simp [test] at * <;> grind

theorem boundary (k f d : Nat) (h : test «rav-nahman-b-yitzhak» True k f) :
    test «rav-nahman-b-yitzhak» False (k+d) f ↔ f-k<d := by
  simp [test] at * <;> grind

end Talmud.KeyDeliveryBoundary
