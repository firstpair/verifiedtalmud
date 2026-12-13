import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 24a:10-11. Rabbi Yehuda HaNasi defers to Rabbi Yose’s earlier permission despite Rav Pappa’s account of scholarly standing.
MODEL: Test a policy requiring deference only to an equal or senior sage. The relative ranks are hypothetical and higher values indicate higher standing. The reported deference supplies a counterexample if the prior authority would rank lower.
-/
namespace Talmud.ElderRulingDeference
open Catalog

def test (v w : Person) (d : Prop) (r s : Nat) := v=«rabi» ∧ w=«rabbi-yose-b-chalafta» ∧ (d → r≤s)

theorem criterion (r s : Nat) (h : s<r) :
    ¬test «rabi» «rabbi-yose-b-chalafta» True r s ∧ test «rabi» «rabbi-yose-b-chalafta» False r s := by
  simp [test,«rabi»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (r s n : Nat) (h : s<r) :
    test «rabi» «rabbi-yose-b-chalafta» True r (s+n) ↔ 0<r-s ∧ r-s≤n := by
  simp [test,«rabi»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ElderRulingDeference
