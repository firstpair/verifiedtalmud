import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 4a:5-7. Rabbi Elazar points to the second tithe in one basket preceding first tithe in the other.
MODEL: Represent a strict schedule for both baskets. Distinct designations have distinct times.
-/
namespace Talmud.TitheInversion
open Catalog

def test (v : Person) (firstA secondA firstB : Nat) := v=«rabbi-elazar-b-pedat» ∧ firstA<secondA ∧ secondA<firstB

theorem delay (a b c x : Nat) (h : test «rabbi-elazar-b-pedat» a b c) :
    ¬test «rabbi-elazar-b-pedat» a (b+x) c ↔ c-b≤x := by
  simp [test] at * <;> omega

theorem possible (a c : Nat) :
    (∃ b, test «rabbi-elazar-b-pedat» a b c) ↔ a+1<c := by
  constructor
  · rintro ⟨b,h⟩; simp [test] at h; omega
  · intro h; exact ⟨a+1, by simp [test]; omega⟩

end Talmud.TitheInversion
