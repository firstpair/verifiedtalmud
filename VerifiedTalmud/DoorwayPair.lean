import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 22a:2. Rav Aḥa son of Rava places the lamp on the right. The conclusion favors the left to flank the entrance opposite the mezuzah.
MODEL: Assume Rabba’s distance condition met. Encode each side by a proposition true on the right.
-/
namespace Talmud.DoorwayPair
open Catalog

def test (v : Person) (lamp : Prop) := v=«rav-aha-b-rava» ∧ lamp

theorem conflict (l m : Prop) (h : test «rav-aha-b-rava» l) :
    ¬(l ↔ m) ↔ ¬m := by
  simp [test] at * <;> grind

theorem forced (l m : Prop) (h : m) :
    (¬(l ↔ m) ∧ ¬test «rav-aha-b-rava» l) ↔ ¬l := by
  simp [test] at * <;> grind

end Talmud.DoorwayPair
