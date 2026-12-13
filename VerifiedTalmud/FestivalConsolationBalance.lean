import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 20a:1-2. Three days of consolation during the festival leave four days of communal participation within seven days of personal mourning.
MODEL: Measure days after the festival from one. Public participation is the remainder after three days already credited. Personal mourning begins anew. Do not infer an answer about the separate thirty-day issue.
-/
namespace Talmud.FestivalConsolationBalance
open Catalog

def test (d : Nat) (p : Prop) := 1≤d ∧ d≤7 ∧ (p ↔ d+3≤7)

theorem criterion (d : Nat) :
    test d False ↔ 5≤d ∧ d≤7 := by
  simp [test] at * <;> grind

theorem boundary (d e : Nat) (p : test d True) (q : test e False) :
    d<e ∧ (e=d+1 ↔ d=4 ∧ e=5) := by
  simp [test] at * <;> grind

end Talmud.FestivalConsolationBalance
