import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 13a:13-15. The challenge to the Rabbi Meir attribution invokes the concession to Rabbi Yehuda on the separated expression ha korban.
MODEL: Test the two reported outcomes under an assumption s equating the formulations. Flags a and b record prohibition in the Mishnah and the baraita. This formulates the question without supplying a resolution.
-/
namespace Talmud.OfferingPronunciationObjection
open Catalog

def test (v w : Person) (s a b : Prop) := v=«rabbi-meir» ∧ w=«rabbi-yehudah-b-ilai» ∧ (s → (a ↔ b))

theorem criterion (a b : Prop) :
    test «rabbi-meir» «rabbi-yehudah-b-ilai» False a b ∧ ¬test «rabbi-meir» «rabbi-yehudah-b-ilai» True a b ↔ ¬(a ↔ b) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (s a b : Prop) (q : test «rabbi-meir» «rabbi-yehudah-b-ilai» s a b) (h : a) :
    (test «rabbi-meir» «rabbi-yehudah-b-ilai» s a False ↔ ¬s) ∧ (s → b) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.OfferingPronunciationObjection
