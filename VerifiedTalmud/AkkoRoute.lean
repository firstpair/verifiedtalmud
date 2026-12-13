import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 2a:3-4. Rabbi Yehuda includes Akko with the north, while Rabbi Meir treats it as local for divorce documents.
MODEL: Study only the overseas-to-local crossing trigger, ignoring additional overseas regional rules. Each endpoint is Akko or undisputed interior.
-/
namespace Talmud.AkkoRoute
open Catalog

def test (v : Person) (a b : Prop) := ¬((a ∧ v=«rabbi-yehudah-b-ilai») ↔ (b ∧ v=«rabbi-yehudah-b-ilai»))

theorem crossing (a b : Prop) :
    (test «rabbi-yehudah-b-ilai» a b ∧ ¬test «rabbi-meir» a b) ↔ ¬(a ↔ b) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem twoLegs (a b c : Prop) :
    test «rabbi-yehudah-b-ilai» a c ↔ ¬(test «rabbi-yehudah-b-ilai» a b ↔ test «rabbi-yehudah-b-ilai» b c) := by
  simp [test,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.AkkoRoute
