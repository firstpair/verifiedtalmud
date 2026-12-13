import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:7:1-3. Gourds kept for seed require prior hardening and food unfitness. Rabbi Yose ben Ḥanina gives a healing test.
MODEL: Assume that the diagnostic outcome agrees with the legal criterion under the stated conditions, without a botanical claim.
-/
namespace Talmud.GourdHealingTest
open Catalog

def test (v : Person) (h f r : Prop) := v=«rabbi-yose-b-chanina» ∧ (((h ∧ f) ↔ ¬r))

theorem criterion (h f r : Prop) (k : test «rabbi-yose-b-chanina» h f r) (q : h) :
    r ↔ ¬f := by
  simp [test] at * <;> grind

theorem boundary (h f r : Prop) (k : test «rabbi-yose-b-chanina» h f r) (q : r) :
    (f → ¬h) ∧ (h → ¬f) := by
  simp [test] at * <;> grind

end Talmud.GourdHealingTest
