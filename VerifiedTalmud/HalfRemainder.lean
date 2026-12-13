import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 42a:2-5. Rabba distinguishes a retained half from sale or gift of the other half. Abaye questions his inference.
MODEL: Use doubled interests split into equal parts and test only complete departure from the former holder’s ownership in this proposed explanation.
-/
namespace Talmud.HalfRemainder
open Catalog

def test (v : Person) (half sold gift : Nat) := v=«rabbah-b-nachmani» ∧ sold+gift=half

theorem balance (h s g : Nat) :
    test «rabbah-b-nachmani» h s g ↔ s≤h ∧ g=h-s := by
  simp [test] at * <;> omega

theorem substitute (h s g d : Nat) (k : test «rabbah-b-nachmani» h s g) :
    test «rabbah-b-nachmani» h (s-d) (g+d) ↔ d≤s := by
  simp [test] at * <;> omega

end Talmud.HalfRemainder
