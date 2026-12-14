import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 124a:14-15. Resh Lakish and Rabbi Yohanan debate the significance of a scarf-sized remnant of hide.
MODEL: Use the alternative recension and fix the remnant at scarf size. Compare the route to purity by majority tearing, measured as torn length versus remainder.
-/
namespace Talmud.TornHideScarfRemainder
open Catalog

def test (v : Person) (h : Prop) (t r : Nat) := r<t ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish» ∧ ¬h)

theorem criterion (h : Prop) (t r : Nat) :
    test «rabbi-yochanan-b-napacha» h t r ∧ ¬test «rabbi-shimon-b-lakish» h t r ↔ h ∧ r<t := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (t r k : Nat) (p : test «rabbi-yochanan-b-napacha» True t r) :
    test «rabbi-shimon-b-lakish» False t (r+k) ↔ k<t-r := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TornHideScarfRemainder
