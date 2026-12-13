import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 22a:9. Resh Lakish transmits a purification route for purchased brine from Rabbi Yehuda Nesia.
MODEL: Test prior purity or successful water contact as sufficient routes only. No claim about other methods or identification among the Nesia namesakes.
-/
namespace Talmud.PurchasedBrineContact
open Catalog

def test (v : Person) (p c : Prop) := v=«rabbi-shimon-b-lakish» ∧ (p ∨ c)

theorem criterion (p c : Prop) :
    test «rabbi-shimon-b-lakish» p c ∧ ¬test «rabbi-shimon-b-lakish» p False ↔ ¬p ∧ c := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) :
    test «rabbi-shimon-b-lakish» False c ∧ test «rabbi-shimon-b-lakish» True c ↔ c := by
  simp [test] at * <;> grind

end Talmud.PurchasedBrineContact
