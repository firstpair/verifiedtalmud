import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 107b:15-16. Rabbi Dosa ben Harkinas endorses sworn recovery for the voluntary provider while Rabban Yohanan ben Zakkai endorses Hanan.
MODEL: Restrict to the absent husband case after an accepted oath about actual expenses. Compare recoverable amounts, ignoring separate contractual arrangements.
-/
namespace Talmud.VoluntarySupportRecovery
open Catalog

def test (v : Person) (e r : Nat) := (v=«rabbi-dosa-b-harkinas» ∧ r=e) ∨ (v=«rabban-yochanan-b-zakkai» ∧ r=0)

theorem criterion (e r : Nat) :
    (test «rabbi-dosa-b-harkinas» e r ∧ test «rabban-yochanan-b-zakkai» e r) ↔ e=0 ∧ r=0 := by
  simp [test,«rabbi-dosa-b-harkinas»,«rabban-yochanan-b-zakkai»] at * <;> grind

theorem boundary (e x y : Nat) (h : test «rabbi-dosa-b-harkinas» e x) (q : test «rabban-yochanan-b-zakkai» e y) :
    x-y=e ∧ (∀ k : Nat, test «rabbi-dosa-b-harkinas» (e+k) (x+k) ∧ test «rabban-yochanan-b-zakkai» (e+k) y) := by
  simp [test,«rabbi-dosa-b-harkinas»,«rabban-yochanan-b-zakkai»] at * <;> grind

end Talmud.VoluntarySupportRecovery
