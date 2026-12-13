import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 66b:5. Rabbi Yose distinguishes barley from wheat between Rabbi Meir’s prohibition and Rabbi Yehuda’s permission.
MODEL: Fix the hot loaf and teruma wine example. Do not infer a general rule for odor.
-/
namespace Talmud.HotLoaf
open Catalog

def test (v : Person) (barley : Prop) := v=«rabbi-meir» ∨ v=«rabbi-yose-b-chalafta» ∧ barley

theorem barley (b : Prop) :
    (test «rabbi-yose-b-chalafta» b ↔ test «rabbi-meir» b) ↔ b := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-meir»]

theorem wheat (b : Prop) :
    (test «rabbi-yose-b-chalafta» b ↔ test «rabbi-yehudah-b-ilai» b) ↔ ¬b := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.HotLoaf
