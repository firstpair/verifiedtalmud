import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:2:10. Yannai gives an indoor tree different treatment for orlah and tithes. The text leaves the Sabbatical year unresolved.
MODEL: Test a single eligibility rule across laws against the stated pair and either possible third answer. True denotes applicability.
-/
namespace Talmud.IndoorTreeDomains
open Catalog

def test (v : Person) (orlah tithe : Prop) := v=«rabbi-yannai» ∧ orlah ∧ ¬tithe

theorem criterion (o t : Prop) (_h : test «rabbi-yannai» o t) :
    ¬(o ↔ t) := by
  simp [test] at * <;> grind

theorem boundary (o t x : Prop) (_h : test «rabbi-yannai» o t) :
    (x ↔ o) ↔ ¬(x ↔ t) := by
  simp [test] at * <;> grind

end Talmud.IndoorTreeDomains
