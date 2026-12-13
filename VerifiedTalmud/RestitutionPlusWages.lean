import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 12b:22. Ḥama reads the return of the child to Jochebed together with the promise of wages as two distinct benefits.
MODEL: Represent return and payment as separate channels. A positive amount records a wage without assigning a monetary value to the child.
-/
namespace Talmud.RestitutionPlusWages
open Catalog

def test (v : Person) (mother : Person) (returned : Prop) (wage : Nat) := v=«rabbi-hama-b-r-hanina» ∧ mother=«yokheved» ∧ returned ∧ 0<wage

theorem criterion (r : Prop) (w k : Nat) :
    test «rabbi-hama-b-r-hanina» «yokheved» r (w+k) ∧ ¬test «rabbi-hama-b-r-hanina» «yokheved» r w ↔ r ∧ w=0 ∧ 0<k := by
  simp [test,«rabbi-hama-b-r-hanina»,«yokheved»] at * <;> grind

theorem boundary (r : Prop) (w k : Nat) (_h : test «rabbi-hama-b-r-hanina» «yokheved» r w) :
    ¬test «rabbi-hama-b-r-hanina» «yokheved» r (w-k) ↔ w≤k := by
  simp [test,«rabbi-hama-b-r-hanina»,«yokheved»] at * <;> grind

end Talmud.RestitutionPlusWages
