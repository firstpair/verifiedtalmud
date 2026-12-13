import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 128a:10. The view reported in both names treats every Israelite as fit for the valuable cloak. The alternative replaces it with suitable clothing.
MODEL: Compare retained value against a proposed cheaper replacement, assuming sale at full value and no expenses.
-/
namespace Talmud.DebtorsCloak
open Catalog

def test (v : Person) (cloak replacement : Nat) := if v=«rabbi-yishmael-b-elisha» ∨ v=«rabbi-akiva» then cloak else replacement

theorem margin (r : Nat) (h : r≤100) :
    1000-(test «rabbi-yishmael-b-elisha» 100 r-r)=900+r := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> omega

theorem strict (c r : Nat) :
    0<test «rabbi-akiva» c r-r ↔ r<c := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> omega

end Talmud.DebtorsCloak
