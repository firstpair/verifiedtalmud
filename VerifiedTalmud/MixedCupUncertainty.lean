import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 34b:19. Rabbi Yehuda proposes a reserve from the mixture, and the objection is reformulated as uncertainty about prior receipt.
MODEL: Fix the spill and assume the proposed reserve contains the needed portion. Model a set of possibilities by whether prior receipt and nonreceipt are each live, and contrast possible with assured recovery on that ground only.
-/
namespace Talmud.MixedCupUncertainty
open Catalog

def test (v : Person) (a r c : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((a → ¬c) ∧ r)

theorem criterion (r c : Prop) :
    test «rabbi-yehudah-b-ilai» False r c ∧ ¬test «rabbi-yehudah-b-ilai» True r c ↔ r ∧ c := by
  simp [test] at * <;> grind

theorem boundary (r c : Prop) (q : r ∨ c) :
    ¬test «rabbi-yehudah-b-ilai» True r c ↔ c := by
  simp [test] at * <;> grind

end Talmud.MixedCupUncertainty
