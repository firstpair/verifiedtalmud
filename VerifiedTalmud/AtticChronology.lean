import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 84b:8. Rabbi Elazar son of Rabbi Shimon’s wife reports no fewer than eighteen and no more than twenty-two years.
MODEL: Use elapsed years with no attempt to date the narrative historically.
-/
namespace Talmud.AtticChronology
open Catalog

def test (v : Person) (start finish : Nat) := v=«rabbi-elazar-b-shimon» ∧ start+18≤finish ∧ finish≤start+22

theorem ambiguity (s a b : Nat) (h : test «rabbi-elazar-b-shimon» s a) (k : test «rabbi-elazar-b-shimon» s b) :
    a≤b+4 ∧ b≤a+4 := by
  simp [test] at * <;> omega

theorem joint (s t : Nat) :
    (∃ f, test «rabbi-elazar-b-shimon» s f ∧ test «rabbi-elazar-b-shimon» t f) ↔ s≤t+4 ∧ t≤s+4 := by
  constructor
  · rintro ⟨f,h,k⟩; simp [test] at *; omega
  · intro h; exact ⟨max s t+18,by simp [test]; omega⟩

end Talmud.AtticChronology
