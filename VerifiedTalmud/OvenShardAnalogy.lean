import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 125a:13-14. Rabbi Meir accepts a useful shard while Rabbi Yehuda disputes continuity of function in the baking example.
MODEL: For this comparison test continuity by matching both the heating arrangement and orientation. No exhaustive rule for unrelated vessels.
-/
namespace Talmud.OvenShardAnalogy
open Catalog

def test (v : Person) (u h o : Prop) := u ∧ (v=«rabbi-meir» ∨ v=«rabbi-yehudah-b-ilai» ∧ h ∧ o)

theorem criterion (u h o : Prop) :
    test «rabbi-meir» u h o ∧ ¬test «rabbi-yehudah-b-ilai» u h o ↔ u ∧ (¬h ∨ ¬o) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (u h o : Prop) (q : test «rabbi-meir» u h o) :
    ¬test «rabbi-yehudah-b-ilai» u True o ∧ ¬test «rabbi-yehudah-b-ilai» u h True ↔ ¬h ∧ ¬o := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.OvenShardAnalogy
