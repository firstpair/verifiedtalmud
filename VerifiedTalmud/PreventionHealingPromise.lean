import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 101a:10. Rabbi Abba asks why healing follows a promise of prevention and Rabbi Yohanan’s reading distinguishes the branches.
MODEL: Let obedience exclude illness and its absence imply illness followed by healing, as a reconstruction of the conditional reading and not a medical claim. The first branch leaves healing unspecified.
-/
namespace Talmud.PreventionHealingPromise
open Catalog

def test (v w : Person) (o i h : Prop) := v=«rabbi-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((o → ¬i) ∧ (¬o → i ∧ h))

theorem criterion (o i h : Prop) (q : test «rabbi-abba» «rabbi-yochanan-b-napacha» o i h) :
    (i ↔ ¬o) ∧ (¬h → o) := by
  simp [test,«rabbi-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (o i : Prop) :
    (test «rabbi-abba» «rabbi-yochanan-b-napacha» o i True ∧ test «rabbi-abba» «rabbi-yochanan-b-napacha» o i False) ↔ o ∧ ¬i := by
  simp [test,«rabbi-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PreventionHealingPromise
