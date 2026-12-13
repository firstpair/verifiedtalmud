import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 107a:18. Rav assigns six months to David’s affliction and associates two withdrawals with it. The count is introduced against forty years of rule.
MODEL: Compare a six-month interval with the broad regnal total. Test linearly ordered months without converting forty years or supplying the next page’s derivation.
-/
namespace Talmud.DavidsSixMonths
open Catalog

def test (v : Person) (king : Person) (reign onset endMonth : Nat) := v=«rav» ∧ king=«king-david» ∧ onset+6=endMonth ∧ endMonth≤reign

theorem criterion (r o s : Nat) (h : test «rav» «king-david» r o s) :
    o+(r-s)=r-6 ∧ o≤r-6 := by
  simp [test,«rav»,«king-david»] at * <;> grind

theorem boundary (r o s k : Nat) (h : test «rav» «king-david» r o s) :
    test «rav» «king-david» r (o+k) (s+k) ↔ k≤r-s := by
  simp [test,«rav»,«king-david»] at * <;> grind

end Talmud.DavidsSixMonths
