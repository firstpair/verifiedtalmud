import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 5:1:3. Rabbi Jonathan son of Rabbi Isaac bar Aha infers tithe exemption from a valid intercalation despite its prohibition.
MODEL: Track the extra month alone. Effective intercalation in the sabbatical year adds an exempt month, without generalizing to the following year or treating validity as permission.
-/
namespace Talmud.ExtraMonthTitheInference
open Catalog

def test (person : Person) (i v e : Prop) := person=«rebbi-jonathan-b-rebbi-isaac-b-aha» ∧ ((i → v) ∧ (i ∧ v → e))

theorem criterion (i v e : Prop) (h : test «rebbi-jonathan-b-rebbi-isaac-b-aha» i v e) (q : i) :
    v ∧ e ∧ ¬test «rebbi-jonathan-b-rebbi-isaac-b-aha» i v False := by
  simp [test] at * <;> grind

theorem boundary (i v e : Prop) (h : test «rebbi-jonathan-b-rebbi-isaac-b-aha» i v e) (q : ¬e) :
    ¬i ∧ test «rebbi-jonathan-b-rebbi-isaac-b-aha» i True e ∧ test «rebbi-jonathan-b-rebbi-isaac-b-aha» i False e := by
  simp [test] at * <;> grind

end Talmud.ExtraMonthTitheInference
