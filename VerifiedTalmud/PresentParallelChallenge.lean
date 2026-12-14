import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98b:8-9. Reish Lakish answers a proposed Amos reading with a present counterpart and Rabbi Yohanan cites Jeremiah instead.
MODEL: Test uniqueness of a three-part parallel using the field guard, town collector and hunger at home. Keep the independent Jeremiah concern separate.
-/
namespace Talmud.PresentParallelChallenge
open Catalog

def test (v w : Person) (f c h j : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((¬(f ∧ c ∧ h) ∨ j))

theorem criterion (f c h : Prop) :
    ¬test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» f c h False ↔ f ∧ c ∧ h := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f c h j : Prop) (q : ¬test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» f c h False) :
    (test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» f c h j ↔ j) ∧ test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» f c False False := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PresentParallelChallenge
