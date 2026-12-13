import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 22b:19. Rabba bar Avuha assigns six of eleven stringencies to both categories and the rest to sacrificial food alone.
MODEL: Number from one in the stated order. Count the applicable portion of each initial segment.
-/
namespace Talmud.ElevenDegrees
open Catalog

def test (v : Person) (n : Nat) (sacred : Bool) := if v=«rabbah-b-avuha» ∧ sacred=true then min n 11 else min n 6

theorem extra (n : Nat) :
    test «rabbah-b-avuha» n true-test «rabbah-b-avuha» n false=min (n-6) 5 := by
  simp [test] at * <;> omega

theorem recover (n k : Nat) (h : 0<k) (p : k<5) :
    test «rabbah-b-avuha» n true-test «rabbah-b-avuha» n false=k ↔ n=k+6 := by
  simp [test] at * <;> omega

end Talmud.ElevenDegrees
