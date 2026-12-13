import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:3:3. The Modiin standard of Rabbi Akiva is compared to the courtyard threshold that Rabbi Yohanan limits to exemption from excision.
MODEL: Compare only that exemption in the quoted standards. Measure from the courtyard threshold, with Modiin a positive distance away. The inserted attribution has variant spelling.
-/
namespace Talmud.DistantThresholdExemption
open Catalog

def test (v : Person) (m x : Nat) := v=«rabbi-akiva» ∧ m≤x ∨ v=«rabbi-yochanan-b-napacha» ∧ 0<m

theorem criterion (m x : Nat) (q : 0<m) :
    test «rabbi-yochanan-b-napacha» m x ∧ ¬test «rabbi-akiva» m x ↔ x<m := by
  simp [test,«rabbi-akiva»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (m x : Nat) (q : 0<m) :
    ¬test «rabbi-akiva» m x ∧ test «rabbi-akiva» m (x+1) ∧ test «rabbi-yochanan-b-napacha» m x ↔ x+1=m := by
  simp [test,«rabbi-akiva»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DistantThresholdExemption
