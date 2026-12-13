import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 3b:6-7. The Gemara rules out moving roof objects as Rav Pappa’s divergent derivative by comparing them with Fire.
MODEL: Hold motion and ordinary wind conditions fixed in the application. Test the argument when involvement of an outside force, ownership and guarding duty are independently varied. A missing premise removes this proof of parity only.
-/
namespace Talmud.WindDrivenParity
open Catalog

def test (v : Person) (f o g : Prop) := v=«rav-pappa» ∧ (f ∧ o ∧ g)

theorem criterion (f o g : Prop) :
    (¬test «rav-pappa» f o g ∧ test «rav-pappa» True o g) ↔ ¬f ∧ o ∧ g := by
  simp [test] at * <;> grind

theorem boundary (f o g : Prop) (h : test «rav-pappa» f o g) :
    ¬test «rav-pappa» f (¬o) g ∧ ¬test «rav-pappa» f o (¬g) ∧ test «rav-pappa» g o f := by
  simp [test] at * <;> grind

end Talmud.WindDrivenParity
