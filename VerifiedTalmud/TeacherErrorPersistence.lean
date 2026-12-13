import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 21a:12. Rava expects teaching errors to disappear while Rav Dimi of Nehardea stresses their persistence.
MODEL: Quantify a limiting illustration only. Of x units taught, e initially wrong, assume complete eventual correction or none. Count retained correct units without assigning a hiring score to either speaker.
-/
namespace Talmud.TeacherErrorPersistence
open Catalog

def test (v : Person) (x e t : Nat) := e≤x ∧ (v=«rava» ∧ t=x ∨ v=«rav-dimi-of-nehardea» ∧ t+e=x)

theorem criterion (x e a b : Nat) (h : test «rava» x e a) (q : test «rav-dimi-of-nehardea» x e b) :
    a-b=e ∧ b≤a := by
  simp [test,«rava»,«rav-dimi-of-nehardea»] at * <;> grind

theorem boundary (x e a b y : Nat) (h : test «rava» x e a) (q : test «rav-dimi-of-nehardea» x e b) (r : y<a) :
    b<y ↔ x-y<e := by
  simp [test,«rava»,«rav-dimi-of-nehardea»] at * <;> grind

end Talmud.TeacherErrorPersistence
