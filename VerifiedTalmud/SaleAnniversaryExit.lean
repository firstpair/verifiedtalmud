import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:2:6. Six years of service end at the beginning of the seventh year measured from sale.
MODEL: Use elapsed whole years with no earlier release. Compare workers with distinct starting years.
-/
namespace Talmud.SaleAnniversaryExit
open Catalog

def test (s e : Nat) := s+6≤e ∧ e<s+7

theorem criterion (s t e f : Nat) (h : test s e) (q : test t f) :
    e+t=f+s ∧ (e=f ↔ s=t) := by
  simp [test] at * <;> grind

theorem boundary (s e : Nat) (h : test s e) :
    ¬test (s+1) e ∧ test (s+1) (e+1) := by
  simp [test] at * <;> grind

end Talmud.SaleAnniversaryExit
