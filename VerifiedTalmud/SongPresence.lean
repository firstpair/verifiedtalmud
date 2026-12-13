import VerifiedTalmud.Catalog

namespace Talmud.SongPresence
open Catalog
set_option autoImplicit false

def complete (p : Person) (k l i s : Prop) := p=«rabbi-shimon-b-elazar» ∧ (k ∧ l ∧ i ∧ s)

theorem song (k l i s : Prop) : (complete «rabbi-shimon-b-elazar» k l i True ∧ ¬ complete «rabbi-shimon-b-elazar» k l i s) ↔ k ∧ l ∧ i ∧ ¬s := by
  unfold complete at *
  grind

theorem partialRepair (k l i s : Prop) (x : ¬ complete «rabbi-shimon-b-elazar» k l i s) (y : complete «rabbi-shimon-b-elazar» k l True s) : ¬i ∧ ¬ complete «rabbi-shimon-b-elazar» True True i True := by
  unfold complete at *
  grind

end Talmud.SongPresence
