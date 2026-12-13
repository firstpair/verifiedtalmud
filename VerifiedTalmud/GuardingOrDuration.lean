import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 38b:1-4. Rabbah excludes sacrificial loaves by the purpose of guarding and Rav Yosef by the permitted eating period.
MODEL: Track only these two qualifications. Days denote complete days of permitted consumption, with the cited day and night represented by one.
-/
namespace Talmud.GuardingOrDuration
open Catalog

def test (v : Person) (g : Prop) (d : Nat) := v=«rabbah-b-nachmani» ∧ g ∨ v=«rav-yosef-b-chiyya» ∧ 7≤d

theorem criterion (d : Nat) :
    (¬test «rabbah-b-nachmani» False d ∧ ¬test «rav-yosef-b-chiyya» False d) ↔ d<7 := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (g : Prop) (d k : Nat) (h : d<7) :
    (test «rabbah-b-nachmani» g (d+k) ∧ test «rav-yosef-b-chiyya» g (d+k)) ↔ g ∧ 7-d≤k ∧ 0<k := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.GuardingOrDuration
