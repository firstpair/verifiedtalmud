import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 74a:7. Rabbi Yoḥanan invokes capacity to combine while Reish Lakish requires the full measure for the Torah prohibition.
MODEL: Positive integral measures within one combination interval. No inference about punishment or rabbinic restrictions.
-/
namespace Talmud.CombiningPotential
open Catalog

def test (v : Person) (amount threshold : Nat) := threshold≤amount ∨ (v=«rabbi-yochanan-b-napacha» ∧ amount>0)

theorem gap (a t : Nat) :
    test «rabbi-yochanan-b-napacha» a t ∧ ¬test «rabbi-shimon-b-lakish» a t ↔ 0<a ∧ a<t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem extension (a b t : Nat) (h : test «rabbi-yochanan-b-napacha» a t) (k : ¬test «rabbi-shimon-b-lakish» a t) :
    (test «rabbi-shimon-b-lakish» (a+b) t ↔ t-a≤b) ∧ 0<t-a ∧ t-a<t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.CombiningPotential
