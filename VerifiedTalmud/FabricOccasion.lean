import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 55b:9. Rabbi Yehuda uses the discomfort that prompted the vow to distinguish wearing from carrying.
MODEL: Assume one motivating use and one contemplated use, each coded true for wearing.
-/
namespace Talmud.FabricOccasion
open Catalog

def test (v : Person) (cause action : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (cause ↔ action)

theorem reverse (c a : Prop) :
    (test «rabbi-yehudah-b-ilai» c a ↔ ¬test «rabbi-yehudah-b-ilai» (¬c) a) := by
  simp [test] at * <;> grind

theorem mirror (c a : Prop) :
    (test «rabbi-yehudah-b-ilai» c a ↔ test «rabbi-yehudah-b-ilai» (¬c) (¬a)) := by
  simp [test] at * <;> grind

end Talmud.FabricOccasion
