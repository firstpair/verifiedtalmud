import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 13:11:3. The superior local payment is invoked against Rabban Shimon ben Gamliel’s rabbinic account.
MODEL: Compare local and foreign units of equal denomination counts by their values. Test an additional interpretive premise excluding a premium under the rabbinic account, not an independent economic law.
-/
namespace Talmud.CurrencyPreferenceEvidence
open Catalog

def test (v : Person) (b : Prop) (l f : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ((b → l≤f))

theorem criterion (l f : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» False l f ∧ ¬test «rabban-shimon-b-gamliel-(ii)» True l f ↔ f<l := by
  simp [test] at * <;> grind

theorem boundary (l f k : Nat) (h : f<l) :
    test «rabban-shimon-b-gamliel-(ii)» True l (f+k) ↔ l-f≤k ∧ 0<k := by
  simp [test] at * <;> grind

end Talmud.CurrencyPreferenceEvidence
