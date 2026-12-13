import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 38a:4-7. Rebbi and the Sages dispute whether blue and white obstruct each other.
MODEL: Record whether any component is fulfilled under the cited baraita, not the later attempts to harmonize the Mishnah.
-/
namespace Talmud.FringeDependence
open Catalog

def fulfilled (v : Option Person) (blue white : Prop) :=
  if v=some «rabi» then blue ∧ white else blue ∨ white

theorem separator (b w : Prop) :
    ¬(fulfilled (some «rabi») b w ↔ fulfilled none b w) ↔ ¬(b↔w) := by
  simp [fulfilled] <;> grind

theorem replacement (b : Prop) :
    (¬fulfilled (some «rabi») b False ∧ fulfilled (some «rabi») b True) ↔ ¬(¬fulfilled none b False ∧ fulfilled none b True) := by
  simp [fulfilled] <;> grind

end Talmud.FringeDependence
