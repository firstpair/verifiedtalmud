import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 2:8:3. Ayvo and Yehuda ask which school conceded. The discussion tests the lifting rule as evidence, then raises an earlier teaching.
MODEL: Represent their alternatives by whether Shammai conceded and allow an earlier pro-lifting teaching before agreement. Use the corrected school names.
-/
namespace Talmud.ConcessionWitness
open Catalog

def test (v : Person) (shammaiConceded earlier supports : Prop) := (v=«rebbi-ayvu-b-naggari» ∨ v=«rabbi-yehudah-b-pazi») ∧ (supports ↔ shammaiConceded ∨ earlier)

theorem criterion (s e : Prop) (h : test «rebbi-ayvu-b-naggari» s e True) :
    (¬s → e) ∧ (¬e → s) := by
  simp [test,«rebbi-ayvu-b-naggari»,«rabbi-yehudah-b-pazi»] at * <;> grind

theorem boundary (e : Prop) :
    test «rebbi-ayvu-b-naggari» True e True ∧ test «rabbi-yehudah-b-pazi» False e True ↔ e := by
  simp [test,«rebbi-ayvu-b-naggari»,«rabbi-yehudah-b-pazi»] at * <;> grind

end Talmud.ConcessionWitness
