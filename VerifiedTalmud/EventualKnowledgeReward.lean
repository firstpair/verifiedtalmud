import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 92a:11. Eleazar speaks of eventual wealth for one with knowledge.
MODEL: Take eventuality as existence of a later or equal time, without a stated deadline or empirical prediction.
-/
namespace Talmud.EventualKnowledgeReward
open Catalog

def test (v : Person) (fromTime : Nat) (rich : Nat → Prop) := v=«rabbi-elazar-b-pedat» ∧ ∃ t, fromTime≤t ∧ rich t

theorem criterion (a b : Nat) (r : Nat → Prop) :
    test «rabbi-elazar-b-pedat» (max a b) r ↔ test «rabbi-elazar-b-pedat» a r ∧ test «rabbi-elazar-b-pedat» b r := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]
    simp [test] <;> grind
  · rw [Nat.max_eq_left h]
    simp [test] <;> grind

theorem boundary (a b : Nat) :
    test «rabbi-elazar-b-pedat» a (fun t => b<t) := by
  exact ⟨rfl,a+b+1,by omega⟩

end Talmud.EventualKnowledgeReward
