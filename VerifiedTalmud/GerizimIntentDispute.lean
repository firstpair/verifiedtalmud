import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:1:13. Rabbi Yehuda objects on intention grounds and Rabbi Yose questions whether such intent is required.
MODEL: Model the intention objection alone with i the contested intent and e other eligibility. Absence of this objection is not an independent ruling on practice.
-/
namespace Talmud.GerizimIntentDispute
open Catalog

def test (v : Person) (i e : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ e ∧ ¬i) ∨ (v=«rabbi-yose-b-chalafta» ∧ e)

theorem criterion (i e : Prop) :
    test «rabbi-yose-b-chalafta» i e ∧ ¬test «rabbi-yehudah-b-ilai» i e ↔ e ∧ i := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (i e : Prop) (q : test «rabbi-yose-b-chalafta» i e) :
    (test «rabbi-yehudah-b-ilai» i e ↔ ¬test «rabbi-yehudah-b-ilai» (¬i) e) ∧ test «rabbi-yose-b-chalafta» (¬i) e := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.GerizimIntentDispute
