import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:5:13. Rabban Shimon ben Gamliel designates each vessel in turn. Rabbi designates them together after lifting all.
MODEL: Compare immediately after each completed stage for the stated totals of four or five. Do not adopt the proposed explanation about nullification.
-/
namespace Talmud.CisternDeclarations
open Catalog

def test (v : Person) (total lifted declared : Nat) := (total=4 ∨ total=5) ∧ lifted≤total ∧ (v=«rabban-shimon-b-gamliel-(ii)» ∧ declared=lifted ∨ v=«rabi» ∧ declared=if lifted=total then total else 0)

theorem criterion (t l a b : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» t l a) (k : test «rabi» t l b) :
    a=b ↔ l=0 ∨ l=t := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabi»] at * <;> grind

theorem boundary (t l a b : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» t l a) (k : test «rabi» t l b) :
    a-b≤4 ∧ (a-b=4 ↔ t=5 ∧ l=4) := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabi»] at * <;> grind

end Talmud.CisternDeclarations
