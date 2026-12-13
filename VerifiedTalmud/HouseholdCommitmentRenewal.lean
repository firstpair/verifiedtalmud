import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 39a:17-18. Rabbi Meir and Rabbi Judah differ over requiring a new commitment on departure from a haver household.
MODEL: Count separate cases of entry from outside and departure by existing members among the listed roles. Each case represents one individual making a single transition.
-/
namespace Talmud.HouseholdCommitmentRenewal
open Catalog

def test (v : Person) (e d x : Nat) := v=«rabbi-meir» ∧ x=e ∨ v=«rabbi-yehudah-b-ilai» ∧ x=e+d

theorem criterion (e d x y : Nat) (q : test «rabbi-meir» e d x) (h : test «rabbi-yehudah-b-ilai» e d y) :
    y-x=d ∧ (x=y ↔ d=0) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (e d x y : Nat) (q : test «rabbi-meir» e d x) (h : test «rabbi-yehudah-b-ilai» e d y) :
    (x*2<y ↔ e<d) ∧ (x*2=y ↔ e=d) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.HouseholdCommitmentRenewal
