import VerifiedTalmud.Catalog
/-! 26b:3. The Gemara’s proposed reading for wool from a blemished animal. Exclude the unblemished case. -/
namespace Talmud.FirstbornWool
open Catalog

def permission (view : Option Person) (pulled : Prop) :=
  (pulled → view = some «akavyah-b-mahalalel») ∧ (¬ pulled → view = some «akavyah-b-mahalalel»)

theorem invariant (v : Option Person) (p : Prop) : permission v p ↔ v = some «akavyah-b-mahalalel» := by
  unfold permission
  grind

theorem endpoints : permission (some «akavyah-b-mahalalel») True ∧ ¬ permission none False := by
  simp [invariant]

end Talmud.FirstbornWool
