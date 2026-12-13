import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 2:6:2. Reish Lakish in Yannai's name compares association with the great Name to a chain revealing a misplaced key.
MODEL: Consider only the parable. A hidden key can be located by a visible chain still attached to it. Hebrew makes the chain the revealing object.
-/
namespace Talmud.KeyAndChain
open Catalog

def found (reader sourceView : Person) (seen linked visible : Prop) :=
  reader=«rabbi-shimon-b-lakish» ∧ sourceView=«rabbi-yannai» ∧ (seen ∨ linked ∧ visible)

theorem increment (s l v : Prop) :
    found «rabbi-shimon-b-lakish» «rabbi-yannai» s l v ∧ ¬s ↔ ¬s ∧ l ∧ v := by
  simp [found]; grind

theorem guarantee (l v : Prop) :
    (∀ s, found «rabbi-shimon-b-lakish» «rabbi-yannai» s l v) ↔ l ∧ v := by
  constructor
  · intro h; simpa [found] using h False
  · intro h s; exact ⟨rfl,rfl,Or.inr h⟩

end Talmud.KeyAndChain
