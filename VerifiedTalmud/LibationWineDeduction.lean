import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:3:15. Assi and Yoḥanan report Ben Bathyra’s sale excluding the value of the libation wine.
MODEL: Use additive whole-value components and one deduction per mixture. No identity is assigned to the ambiguous Ben Bathyra.
-/
namespace Talmud.LibationWineDeduction
open Catalog

def test (v : Person) (colleague : Person) (gross excluded proceeds : Nat) := v=«rabbi-assi» ∧ colleague=«rabbi-yochanan-b-napacha» ∧ gross=excluded+proceeds

theorem criterion (a b c x y z : Nat) (_h : test «rabbi-assi» «rabbi-yochanan-b-napacha» a b c) (_k : test «rabbi-assi» «rabbi-yochanan-b-napacha» x y z) :
    test «rabbi-assi» «rabbi-yochanan-b-napacha» (a+x) (b+y) (c+z) := by
  simp [test,«rabbi-assi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b c x y z : Nat) (_h : test «rabbi-assi» «rabbi-yochanan-b-napacha» a b c) (_k : test «rabbi-assi» «rabbi-yochanan-b-napacha» x y z) :
    c=z ↔ a+y=x+b := by
  simp [test,«rabbi-assi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.LibationWineDeduction
