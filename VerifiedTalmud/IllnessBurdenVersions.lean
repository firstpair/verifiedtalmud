import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:5:3. Rabbi Ammi distinguishes cases by cause and the report in Rabbi Abba bar Zavda’s name removes the burden in either case.
MODEL: For the ill person in this report let c denote a voluntary cause and e exemption from the burden. Compare these two statements only without reconciling the subsequent measure table.
-/
namespace Talmud.IllnessBurdenVersions
open Catalog

def test (v : Person) (c e : Prop) := (v=«rabbi-ammi» ∧ (e ↔ ¬c)) ∨ (v=«rebbi-abba-b-zavida» ∧ e)

theorem criterion (c e : Prop) :
    (test «rabbi-ammi» c e ∧ test «rebbi-abba-b-zavida» c e) ↔ ¬c ∧ e := by
  simp [test,«rabbi-ammi»,«rebbi-abba-b-zavida»] at * <;> grind

theorem boundary (c e : Prop) (h : test «rabbi-ammi» c e) :
    (test «rebbi-abba-b-zavida» c (¬e) ↔ c) ∧ ¬test «rabbi-ammi» (¬c) e := by
  simp [test,«rabbi-ammi»,«rebbi-abba-b-zavida»] at * <;> grind

end Talmud.IllnessBurdenVersions
