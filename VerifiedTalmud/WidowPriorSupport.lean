import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:8:4. Rabbi Abba conditions continued support on prior support and the passage distinguishes writing over from sale.
MODEL: Model the proposal for the widow only. Do not resolve differences about transmission of the minors’ ruling.
-/
namespace Talmud.WidowPriorSupport
open Catalog

def test (v : Person) (p s : Prop) := v=«rabbi-abba» ∧ (p ∧ ¬s)

theorem criterion (p s : Prop) :
    test «rabbi-abba» p False ∧ ¬test «rabbi-abba» p s ↔ p ∧ s := by
  simp [test] at * <;> grind

theorem boundary (p s q : Prop) (h : test «rabbi-abba» p s) :
    test «rabbi-abba» q s ↔ (p → q) := by
  simp [test] at * <;> grind

end Talmud.WidowPriorSupport
