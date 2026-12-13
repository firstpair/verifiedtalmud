import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 59a:10-15. Rav and Rabbi Yoḥanan differ on whether living offerings remain rejected after the altar is restored.
MODEL: Assume designation before damage. Model a single interval of damage and distinguish slaughter then from survival until repair.
-/
namespace Talmud.AltarRecovery
open Catalog

def test (v : Person) (damage repair event : Nat) := damage≤event ∧ (event<repair ∨ v=«rabbi-yochanan-b-napacha»)

theorem split (d r t : Nat) (h : d<r) :
    (test «rabbi-yochanan-b-napacha» d r t ∧ ¬test «rav» d r t) ↔ r≤t := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem delay (d r t k : Nat) (h : test «rav» d r t) :
    (test «rabbi-yochanan-b-napacha» d r (t+k) ∧ ¬test «rav» d r (t+k)) ↔ r-t≤k := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.AltarRecovery
