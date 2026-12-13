import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:2:13. Rabbi Elazar bar Yose and Rabbi Yose son of Rabbi Abun give competing counts of eighty and three hundred in the barber story.
MODEL: Test how much absolute error a hypothetical single count would need to tolerate. This does not reconcile the reports or assume historical accuracy.
-/
namespace Talmud.BarberCountDiscrepancy
open Catalog

def test (v : Person) (x e : Nat) := v=«rabbi-elazar-b-yose» ∧ x≤80+e ∧ 80≤x+e ∨ v=«rebbi-yose-b-rebbu-abun» ∧ x≤300+e ∧ 300≤x+e

theorem criterion (x e : Nat) (h : test «rabbi-elazar-b-yose» x e) (q : test «rebbi-yose-b-rebbu-abun» x e) :
    110≤e ∧ 300-e≤x ∧ x≤80+e := by
  simp [test,«rabbi-elazar-b-yose»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (x : Nat) :
    test «rabbi-elazar-b-yose» x 110 ∧ test «rebbi-yose-b-rebbu-abun» x 110 ↔ x=190 := by
  simp [test,«rabbi-elazar-b-yose»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.BarberCountDiscrepancy
