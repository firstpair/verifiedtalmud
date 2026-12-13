import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 5b:12-13. Rav Naḥman defends Shmuel’s two-judge judgment by distinguishing the bench’s original constitution.
MODEL: Only unanimous remaining votes and either two intended judges or three with one abstention. Distinguish validity from approval.
-/
namespace Talmud.OriginalBench
open Catalog

def test (v : Person) (intended abstentions : Nat) := v=«shmuel-(amora)» ∧ intended-abstentions=2 ∧ intended=2

theorem history (n a : Nat) (h : n-a=2) :
    test «shmuel-(amora)» n a ↔ a=0 := by
  simp [test] at * <;> omega

theorem impossible :
    ¬∃ f : Nat → Prop, ∀ n a, (n=2 ∧ a=0 ∨ n=3 ∧ a=1) → (test «shmuel-(amora)» n a ↔ f (n-a)) := by
  rintro ⟨f,h⟩; have u:=h 2 0 (by decide); have v:=h 3 1 (by decide); simp [test] at u v; contradiction

end Talmud.OriginalBench
