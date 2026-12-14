import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 4:5:4. Rabban Shimon ben Gamliel compares the widow’s eligibility with the daughter’s.
MODEL: Use eligibility for the same prospective spouse holding other restrictions fixed. Compare pairs of cases rather than assuming a status for any listed group.
-/
namespace Talmud.DaughterWidowComparison
open Catalog

def test (v : Person) (d a : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (((d → a) ∧ (¬d → ¬a)))

theorem criterion (d a b c : Prop) (q : test «rabban-shimon-b-gamliel-(ii)» d a) (h : test «rabban-shimon-b-gamliel-(ii)» b c) :
    ¬(a ↔ c) ↔ ¬(d ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (d a : Prop) (q : test «rabban-shimon-b-gamliel-(ii)» d a) :
    test «rabban-shimon-b-gamliel-(ii)» (¬d) (¬a) ∧ ¬test «rabban-shimon-b-gamliel-(ii)» (¬d) a := by
  simp [test] at * <;> grind

end Talmud.DaughterWidowComparison
