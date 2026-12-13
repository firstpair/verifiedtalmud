import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:8:5. Rabbi Yose ben Abun qualifies the end of Nisan by the solar season and Rabbi Samuel bar Isaac distinguishes prior rain.
MODEL: Test their conjunction as a possible combined reading of the adverse sign. Use t for the last day of the seasonal month and d for the rain date, leaving earlier dates unclassified.
-/
namespace Talmud.SeasonalNisanRainSign
open Catalog

def test (v w : Person) (e : Prop) (t d : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ w=«rabbi-shmuel-b-yitzhak» ∧ (t<d ∧ ¬e)

theorem criterion (e : Prop) (t d : Nat) :
    ¬test «rebbi-yose-b-rebbu-abun» «rabbi-shmuel-b-yitzhak» e t d ↔ d≤t ∨ e := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

theorem boundary (e : Prop) (t d k : Nat) :
    test «rebbi-yose-b-rebbu-abun» «rabbi-shmuel-b-yitzhak» e t d ∧ ¬test «rebbi-yose-b-rebbu-abun» «rabbi-shmuel-b-yitzhak» e (t+k) d ↔ ¬e ∧ t<d ∧ d-t≤k := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

end Talmud.SeasonalNisanRainSign
