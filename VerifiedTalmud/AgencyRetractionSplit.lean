import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 1:5:1. Rabbi Meir permits retraction for both documents while the Sages distinguish manumission from divorce.
MODEL: Compare living senders in the stated transfer instruction before final delivery. The flag marks Meir’s position versus the opposing interpretation of benefit in absence.
-/
namespace Talmud.AgencyRetractionSplit
open Catalog

def test (v : Person) (m l s : Prop) := v=«rabbi-meir» ∧ (l ∧ (m ∨ ¬s))

theorem criterion (l s : Prop) :
    test «rabbi-meir» True l s ∧ ¬test «rabbi-meir» False l s ↔ l ∧ s := by
  simp [test] at * <;> grind

theorem boundary (m l s : Prop) (q : test «rabbi-meir» m l s) :
    ¬test «rabbi-meir» m l (¬s) ↔ ¬m ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.AgencyRetractionSplit
