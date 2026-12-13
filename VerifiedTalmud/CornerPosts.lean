import VerifiedTalmud.Catalog

namespace Talmud.CornerPosts
open Catalog

/- SOURCE: Menachot 34a:4.
MODELING: For a corner opening Ashi objects to absent posts. Ameimar counts wall ends. Hold all other factors fixed. -/

def objection (p : Person) (freestanding : Prop) (required : Prop) := p=«rav-ashi» ∧ (required → freestanding)

def reply (p : Person) (freestanding : Prop) (ends : Prop) (required : Prop) := p=«amemar» ∧ (required ↔ freestanding ∨ ends)

theorem decisiveStructure (freestanding : Prop) (ends : Prop) (required : Prop) : reply «amemar» freestanding ends required → (¬objection «rav-ashi» freestanding required ↔ ends ∧ ¬freestanding) := by
  unfold objection reply at *
  grind

theorem noPosts (freestanding : Prop) (ends : Prop) (required : Prop) : reply «amemar» freestanding ends required → objection «rav-ashi» freestanding required → ¬freestanding → ¬ends ∧ ¬required := by
  unfold objection reply at *
  grind

end Talmud.CornerPosts
