import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 27b:17. The Sages exclude Rabbi Zechariah ben HaKatzav’s own testimony concerning his wife despite continuous observation.
MODEL: Count admissible observers only, granting independent observers admissibility. No conclusion on how many suffice legally.
-/
namespace Talmud.SpousalWitness
open Catalog

def test (v : Person) (independent own count : Nat) := v=«rabbi-zechariah-b-hakatzav» ∧ count+own=independent+own

theorem insufficient (a b c : Nat) (h : test «rabbi-zechariah-b-hakatzav» a b c) :
    (c=0 ∧ a+b>0) ↔ a=0 ∧ b>0 := by
  simp [test] at * <;> omega

theorem stable (a b c d e : Nat) (h : test «rabbi-zechariah-b-hakatzav» a b c) (k : test «rabbi-zechariah-b-hakatzav» a d e) :
    c=e := by
  simp [test] at * <;> omega

end Talmud.SpousalWitness
