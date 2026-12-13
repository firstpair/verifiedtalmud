import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 109a:1-3. The Mishnah and Rabbi Yose son of Rabbi Yehuda’s account place Admon’s disagreement in different pledge cases.
MODEL: Compare the right to demand marriage or release in the two reports. The alternative report includes the self-pledge made in expectation of the father’s payment. The first index represents the Mishnah’s account of Admon.
-/
namespace Talmud.AdmonPledgeVersions
open Catalog

def test (v : Person) (f a : Prop) := v=«admon» ∧ f ∧ a ∨ v=«rabbi-yose-b-yehudah» ∧ (f ∨ a)

theorem criterion (f a : Prop) :
    (test «rabbi-yose-b-yehudah» f a ∧ ¬test «admon» f a) ↔ ¬(f ↔ a) := by
  simp [test,«admon»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (f : Prop) :
    (test «admon» f True ∧ ¬test «admon» f False ↔ f) ∧ (test «rabbi-yose-b-yehudah» f True ∧ ¬test «rabbi-yose-b-yehudah» f False ↔ ¬f) := by
  simp [test,«admon»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.AdmonPledgeVersions
