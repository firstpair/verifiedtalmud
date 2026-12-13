import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 37a:6-8. Rava appeals to majority. Rav Naḥman says failure of the expected sign weakens that argument.
MODEL: Model only whether the appeal stands, taking the sign as a textual assumption without a medical claim.
-/
namespace Talmud.GestationRebuttal
open Catalog

def test (v : Person) (nine seven : Nat) (sign : Prop) := nine>seven ∧ (v=«rava» ∨ v=«rav-nachman-b-yaakov» ∧ sign)

theorem criterion (n s : Nat) (p : Prop) :
    test «rava» n s p ∧ ¬test «rav-nachman-b-yaakov» n s p ↔ s<n ∧ ¬p := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (n s d : Nat) (p : Prop) :
    test «rav-nachman-b-yaakov» (n+d) (s+d) p ↔ test «rav-nachman-b-yaakov» n s p := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.GestationRebuttal
