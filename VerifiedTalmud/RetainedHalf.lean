import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 18a:15-19. One proposed reconciliation combines Sumakhos’s full assessment and Rabbi Yehuda’s retained half against the animal.
MODEL: Compare full assessment with realizable collection if the first half is capped by animal value. Application to an initially forewarned case is challenged.
-/
namespace Talmud.RetainedHalf
open Catalog

def test (v : Person) (half value : Nat) := half+(if v=«sumkhos» then half else min half value)

theorem gap (h v : Nat) :
    test «sumkhos» h v-test «rabbi-yehudah-b-ilai» h v=h-v := by
  simp [test,«sumkhos»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem saturation (h v : Nat) :
    test «sumkhos» h v=test «rabbi-yehudah-b-ilai» h v ↔ h≤v := by
  simp [test,«sumkhos»,«rabbi-yehudah-b-ilai»] at * <;> omega

end Talmud.RetainedHalf
