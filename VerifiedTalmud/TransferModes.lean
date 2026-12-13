import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 20a:6. Rabbi Meir permits sale and gift to both recipients. Rabbi Yehuda pairs each with one mode.
MODEL: Restrict to the two recipient classes and the carcass in this verse.
-/
namespace Talmud.TransferModes
open Catalog

def test (v : Person) (resident gift : Prop) := v=«rabbi-meir» ∨ (resident ↔ gift)

theorem gap (r g : Prop) :
    (test «rabbi-meir» r g ∧ ¬test «rabbi-yehudah-b-ilai» r g) ↔ ¬(r ↔ g) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem symmetry (r g : Prop) :
    (test «rabbi-yehudah-b-ilai» r g ↔ test «rabbi-yehudah-b-ilai» (¬r) (¬g)) ∧ ¬(test «rabbi-yehudah-b-ilai» r g ↔ test «rabbi-yehudah-b-ilai» r (¬g)) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.TransferModes
