import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:3:3. Rabbi asks for continuity of those who attended him in life.
MODEL: Treat the request as retaining each attendant with no restriction on additional helpers. Individuals are indexed by natural numbers.
-/
namespace Talmud.ServiceContinuity
open Catalog

def test (v : Person) (life later : Nat → Prop) := v=«rabi» ∧ ∀ i, life i → later i

theorem criterion (a b c : Nat → Prop) (_h : test «rabi» a b) (_k : test «rabi» b c) :
    test «rabi» a c := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat → Prop) (_h : test «rabi» a b) (i : Nat) :
    test «rabi» a (fun j => b j ∧ j≠i) ↔ ¬a i := by
  simp [test] at * <;> grind

end Talmud.ServiceContinuity
