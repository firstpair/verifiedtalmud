import VerifiedTalmud.Catalog
/-! 29a:2–5. Separate the public representative’s general intention from a private person’s need for specific intention. Other qualifications of the listener and sound are held fixed. -/
namespace Talmud.ListenerIntent
open Catalog

def fulfills (teacher : Person) (representative listener specific : Prop) :=
  teacher = «rabbi-yose-b-chalafta» ∧ listener ∧ (representative ∨ specific)

theorem change (l s : Prop) :
    fulfills «rabbi-yose-b-chalafta» True l s ∧ ¬ fulfills «rabbi-yose-b-chalafta» False l s ↔ l ∧ ¬ s := by
  simp [fulfills]
  exact Or.inl

theorem indispensable (p s : Prop) : ¬ fulfills «rabbi-yose-b-chalafta» p False s := by
  simp [fulfills]

theorem robust (l s : Prop) : (∀ p : Prop, fulfills «rabbi-yose-b-chalafta» p l s) ↔ l ∧ s := by
  constructor
  · intro h
    simpa [fulfills] using h False
  · rintro ⟨a,b⟩ p
    exact ⟨rfl,a,Or.inr b⟩

end Talmud.ListenerIntent
