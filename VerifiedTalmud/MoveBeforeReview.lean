import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Beitzah 3:5:2. MODELING Test Yose son of Bun’s explanation of taking the animal outside. If inspection triggers a prohibition on moving it, reordering the steps matters. No rule about the light level is inferred. -/
namespace Talmud.MoveBeforeReview
open Catalog

def after (p : Person) (barred need : Prop) := p = «rebbi-yose-b-rebbu-abun» ∧ (need → ¬barred)
def before (p : Person) (permitted : Prop) := p = «rebbi-yose-b-rebbu-abun» ∧ permitted
theorem precisely (barred need : Prop) :
    before «rebbi-yose-b-rebbu-abun» True ∧ ¬after «rebbi-yose-b-rebbu-abun» barred need ↔ barred ∧ need := by
  simp [before,after]
  grind
theorem robust (need : Prop) :
    (∀ result, after «rebbi-yose-b-rebbu-abun» result need) ↔ ¬need := by
  simp [after]
  exact ⟨fun h n => h True n trivial, fun h _ n => False.elim (h n)⟩
theorem noNeed (r : Prop) : after «rebbi-yose-b-rebbu-abun» r False := ⟨rfl,False.elim⟩

end Talmud.MoveBeforeReview
