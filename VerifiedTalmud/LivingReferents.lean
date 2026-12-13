import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 5a:18. The passage invokes Dathan and Abiram's continued life to argue for a nonliteral sense of death.
MODEL: Test the two senses proposed here. The earlier death description precedes a report of life.
-/
namespace Talmud.LivingReferents
open Catalog

def fits (p : Person) (literal alive poor : Prop) :=
  p = «aviram1» ∧ ((literal ∧ ¬ alive) ∨ (¬ literal ∧ poor))

theorem aliveCase (l p : Prop) :
    fits «aviram1» l True p ↔ ¬ l ∧ p := by
  simp [fits]

theorem alternative (p other : Prop) :
    (∃ l, fits «aviram1» l True p ∨ other) ↔ p ∨ other := by
  constructor
  · rintro ⟨l,h⟩; exact h.imp (fun a => ((aliveCase l p).mp a).2) id
  · intro h; exact ⟨False, h.imp (fun a => (aliveCase False p).mpr ⟨id,a⟩) id⟩

theorem scope :
    ¬ ∀ p q, (∃ l, fits «aviram1» l True p ∨ q) → p := by
  intro h
  exact h False True ((alternative _ _).mpr (Or.inr trivial))

end Talmud.LivingReferents
