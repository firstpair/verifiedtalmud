import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 24a:8. Rav Huna son of Rav Yehoshua explains Rabbi Yehuda’s precaution by a special stringency for atonement.
MODEL: Model the same contingency in ordinary and specially guarded cases. Treat ordinary concern and a special stringency as alternative reasons. Infer no frequency of the event.
-/
namespace Talmud.AtonementSafeguard
open Catalog

def test (v w : Person) (o c s : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rav-huna-b-r-yehoshua» ∧ (o ∨ c ∧ s)

theorem criterion (o s : Prop) :
    (test «rabbi-yehudah-b-ilai» «rav-huna-b-r-yehoshua» o True s ∧ ¬test «rabbi-yehudah-b-ilai» «rav-huna-b-r-yehoshua» o False s) ↔ ¬o ∧ s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (c s : Prop) :
    (∀ o : Prop, test «rabbi-yehudah-b-ilai» «rav-huna-b-r-yehoshua» o c s → o) ↔ ¬(c ∧ s) := by
  constructor
  · intro h
    specialize h False
    simp [test] at h
    grind
  · intro h o ho
    simp [test] at ho
    grind

end Talmud.AtonementSafeguard
