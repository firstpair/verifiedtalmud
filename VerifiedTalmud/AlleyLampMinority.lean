import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:6:6. Rabbi Abbahu reports Rabbi Yohanan allowing the lamp blessing on account of the one Jewish resident.
MODEL: Fix the single qualifying resident and n others in the stated mixed alley, t total residents. Compare this permission with a hypothetical strict-majority requirement, without inferring a rule for other lights.
-/
namespace Talmud.AlleyLampMinority
open Catalog

def test (v w : Person) (n t : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (0<n ∧ t=n+1)

theorem criterion (n t : Nat) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» n t) :
    2≤t ∧ (2=t ↔ n=1) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (n t x : Nat) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» n t) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» (n+x+1) (t+x+1) ∧ 2<t+x+1 := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AlleyLampMinority
