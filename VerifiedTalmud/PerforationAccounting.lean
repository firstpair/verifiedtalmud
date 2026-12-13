import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 42b:7-10. Rav Avira reports Rava’s perforated spleen case. Its inclusion challenges the proposed grouping of eight perforations into one.
MODEL: Compare the suggested seven additions with the tally after absorbing this one into the existing category. Other groups held fixed.
-/
namespace Talmud.PerforationAccounting
open Catalog

def test (v : Person) (old extra new : Nat) := v=«rava» ∧ old≥8 ∧ extra≥1 ∧ new+7+1=old+extra

theorem criterion (o e n : Nat) (h : test «rava» o e n) :
    n=o ↔ e=8 := by
  simp [test] at * <;> grind

theorem boundary (o n : Nat) (h : test «rava» o 7 n) :
    n+1=o ∧ ¬test «rava» o 7 o := by
  simp [test] at * <;> grind

end Talmud.PerforationAccounting
