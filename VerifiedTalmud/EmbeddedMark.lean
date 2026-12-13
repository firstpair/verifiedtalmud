import VerifiedTalmud.Catalog

namespace Talmud.EmbeddedMark
open Catalog
set_option autoImplicit false

/- Compare embedded items with an apparently placed item resting
   on top. Other identifying signs are held absent. -/
def mark (speaker : Person) (privateDomain embedded : Prop) :=
  speaker = «rabbi-yehudah-b-ilai» ∧ (privateDomain ∨ embedded)

theorem venue_test (e : Prop) :
    mark «rabbi-yehudah-b-ilai» True e ∧
      ¬mark «rabbi-yehudah-b-ilai» False e ↔ ¬e := by
  simp [mark]

theorem same_status (x y e f : Prop) :
    (mark «rabbi-yehudah-b-ilai» x e ↔ mark «rabbi-yehudah-b-ilai» y f) ↔
    ((¬x ∧ ¬e) ↔ (¬y ∧ ¬f)) := by
  unfold mark
  grind

theorem no_uniqueness :
    ∃ x e y f, mark «rabbi-yehudah-b-ilai» x e ∧
      mark «rabbi-yehudah-b-ilai» y f ∧ ¬(x ↔ y) ∧ ¬(e ↔ f) := by
  exact ⟨True,False,False,True,by simp [mark]⟩

end Talmud.EmbeddedMark
