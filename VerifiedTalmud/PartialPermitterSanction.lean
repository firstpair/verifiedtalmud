import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 14b:12. Rabbi Meir and the Rabbis disagree about intention during only one of the two permitting acts.
MODEL: Let h and f denote intent at the handful and frankincense stages and m select Meir. Compare the sanction test under the otherwise qualified act. Do not identify absence of the sanction with validity.
-/
namespace Talmud.PartialPermitterSanction
open Catalog

def test (v : Person) (h f m : Prop) := v=«rabbi-meir» ∧ ((m ∧ (h ∨ f)) ∨ (h ∧ f))

theorem criterion (h f : Prop) :
    test «rabbi-meir» h f True ∧ ¬test «rabbi-meir» h f False ↔ ¬(h ↔ f) := by
  simp [test] at * <;> grind

theorem boundary (h f m : Prop) :
    test «rabbi-meir» h f m ↔ ¬test «rabbi-meir» (¬h) (¬f) (¬m) := by
  simp [test] at * <;> grind

end Talmud.PartialPermitterSanction
