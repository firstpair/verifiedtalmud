import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 5a:15. Rabbi Alexandri argues from the many measures of the sea to one measure in a person.
MODEL: Test the homily’s implicit downward closure under a fixed disturbance. Treat this as an analogical premise, not as hydrodynamics.
-/
namespace Talmud.WindComparisonPremise
open Catalog

def test (v : Person) (sea : Nat) (disturbed : Nat → Prop) := v=«rabbi-alexandri» ∧ 1<sea ∧ disturbed sea ∧ ∀ a b, 0<a → a≤b → disturbed b → disturbed a

theorem criterion (s : Nat) (p : Nat → Prop) (h : test «rabbi-alexandri» s p) :
    p 1 ∧ ∀ a, 1≤a → a≤s → p a := by
  obtain ⟨_,q,r,k⟩ := h
  exact ⟨k 1 s (by omega) (by omega) r,fun a ha hb => k a s ha hb r⟩

theorem boundary (s : Nat) (k : 1<s) :
    ∃ p : Nat → Prop, p s ∧ ¬p 1 ∧ ¬test «rabbi-alexandri» s p := by
  refine ⟨fun a => a=s,rfl,by simp <;> omega,?_⟩
  intro h
  have q := (criterion s _ h).1
  change 1=s at q
  omega

end Talmud.WindComparisonPremise
