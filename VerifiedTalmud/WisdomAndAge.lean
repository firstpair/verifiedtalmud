import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 32b:12-14. Rabbi Yose the Galilean includes the young scholar. Issi includes all the aged. The earlier reading demands age and wisdom.
MODEL: Compare eligibility under the two express grounds. Do not infer that the speakers reject every unmentioned case.
-/
namespace Talmud.WisdomAndAge
open Catalog

def test (v : Person) (old wise : Prop) := v=«rabbi-yose-hagelili» ∧ wise ∨ v=«issi-b-yehudah» ∧ old

theorem criterion (o w : Prop) :
    test «rabbi-yose-hagelili» o w ∧ test «issi-b-yehudah» o w ↔ o ∧ w := by
  simp [test,«rabbi-yose-hagelili»,«issi-b-yehudah»] at * <;> grind

theorem boundary (o w : Prop) :
    ¬(test «rabbi-yose-hagelili» o w ↔ test «issi-b-yehudah» o w) ↔ (o ↔ ¬w) := by
  simp [test,«rabbi-yose-hagelili»,«issi-b-yehudah»] at * <;> grind

end Talmud.WisdomAndAge
