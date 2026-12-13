import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 4b:2-3. The Gemara challenges extending the post-Passover exchange case to a Torah prohibition because the source could follow Rabbi Shimon.
MODEL: Parameterize a proof by whether rabbinic evidence suffices. No final attribution chosen.
-/
namespace Talmud.ExchangeProof
open Catalog

def test (v : Person) (rabbinicEnough : Prop) := v=«rabbi-yehudah-b-ilai» ∨ rabbinicEnough

theorem gap (r : Prop) :
    (test «rabbi-yehudah-b-ilai» r ∧ ¬test «shimon-bar-yochai» r) ↔ ¬r := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem robust (r : Prop) :
    (test «rabbi-yehudah-b-ilai» r ∧ test «shimon-bar-yochai» r) ↔ r := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ExchangeProof
