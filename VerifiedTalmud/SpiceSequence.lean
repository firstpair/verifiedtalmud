import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 52a:3-6. Rabbi Yehuda fixes grace first, whereas the Mishnah attributed to Rabbi Meir places the lamp first. The schools differ in the internal order.
MODEL: Track only grace first and lamp before spices. Havdala is last in all candidates.
-/
namespace Talmud.SpiceSequence
open Catalog

def test (v : Person) (shammai graceFirst lampFirst : Prop) := (graceFirst ↔ v=«rabbi-yehudah-b-ilai») ∧ (lampFirst ↔ (v=«rabbi-meir» ∨ shammai))

theorem identify (s : Prop) :
    test «rabbi-yehudah-b-ilai» s True True ↔ s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem ambiguity (s : Prop) :
    test «rabbi-meir» s False True ∧ ¬test «rabbi-meir» s True True := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.SpiceSequence
