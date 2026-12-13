import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 54a:5. Rabbi’s separate recitations are repeated over the cup for his household while Rabbi Hiyya gathers the blessings.
MODEL: Model one of the blessings encountered before the cup, distinguishing its first time and the household recitation time. Assume the gathered reading occurs at the cup.
-/
namespace Talmud.HouseholdBlessingSequence
open Catalog

def test (v : Person) (e f t : Nat) := e<t ∧ (v=«rabi» ∧ f=e ∨ v=«rabbi-chiyya» ∧ f=t)

theorem criterion (e t x y : Nat) (h : test «rabi» e x t) (q : test «rabbi-chiyya» e y t) :
    x<y ∧ y-x=t-e := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

theorem boundary (e t x : Nat) (h : test «rabi» e x t) :
    test «rabbi-chiyya» e (x+(t-e)) t ∧ ¬test «rabbi-chiyya» e x t := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

end Talmud.HouseholdBlessingSequence
