import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 26b:5-8. Reish Lakish infers susceptibility from ‘pure table’. The Gemara invokes movement while loaded and then considers coating.
MODEL: Model the portability requirement as necessary unless a separate route supplies susceptibility. Leave the coating objection conditional.
-/
namespace Talmud.LoadedTable
open Catalog

def consistent (v : Person) (full empty other : Prop) :=
  v=«rabbi-shimon-b-lakish» ∧ (other ∨ (full ∧ empty))

theorem necessary (a b : Prop) :
    (∀ f, consistent «rabbi-shimon-b-lakish» f a b → f) ↔ ¬b := by
  constructor
  · intro h k; exact h False ⟨rfl,.inl k⟩
  · unfold consistent; grind

theorem missing (f e : Prop) :
    (∀ o, consistent «rabbi-shimon-b-lakish» f e o) ↔ f ∧ e := by
  constructor
  · intro h; simpa [consistent] using h False
  · intro h o; exact ⟨rfl,.inr h⟩

end Talmud.LoadedTable
