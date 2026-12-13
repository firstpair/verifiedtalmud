import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 130b:5. Reish Lakish reports Rabbi Yehuda HaNasi’s account of the objection to reliance on Rabbi Eliezer.
MODEL: Count support on the two sides and model the Shammuti objection as an independent ground without deciding its historical explanation. The first side is an individual in the reported case. Compare the force of the majority ground if support changes.
-/
namespace Talmud.MajorityObjectionIndependence
open Catalog

def test (v w : Person) (s : Prop) (a b : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rabi» ∧ (s ∨ a<b)

theorem criterion (s : Prop) (a b : Nat) :
    test «rabbi-shimon-b-lakish» «rabi» s a b ∧ ¬test «rabbi-shimon-b-lakish» «rabi» s b a ↔ ¬s ∧ a<b := by
  simp [test,«rabbi-shimon-b-lakish»,«rabi»] at * <;> grind

theorem boundary (a b k : Nat) :
    ¬test «rabbi-shimon-b-lakish» «rabi» False (a+k) b ↔ b-a≤k := by
  simp [test,«rabbi-shimon-b-lakish»,«rabi»] at * <;> grind

end Talmud.MajorityObjectionIndependence
