import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 33a:13. Reish Lakish removes the ownership distinction and Rav Ashi rejects a vessel distinction.
MODEL: Start from the restricted case of our wineskins and vary each extension independently. Keep the preceding treatment fixed.
-/
namespace Talmud.WineskinOriginExtension
open Catalog

def test (v w : Person) (l r c k : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«rav-ashi» ∧ ((l ∨ c) ∧ (r ∨ k))

theorem criterion (c k : Prop) :
    test «rabbi-shimon-b-lakish» «rav-ashi» True True c k ∧ ¬test «rabbi-shimon-b-lakish» «rav-ashi» True False c k ∧ ¬test «rabbi-shimon-b-lakish» «rav-ashi» False True c k ↔ ¬c ∧ ¬k := by
  simp [test,«rabbi-shimon-b-lakish»,«rav-ashi»] at * <;> grind

theorem boundary (l r : Prop) :
    test «rabbi-shimon-b-lakish» «rav-ashi» l r False True ∧ test «rabbi-shimon-b-lakish» «rav-ashi» l r True False ↔ test «rabbi-shimon-b-lakish» «rav-ashi» l r False False := by
  simp [test,«rabbi-shimon-b-lakish»,«rav-ashi»] at * <;> grind

end Talmud.WineskinOriginExtension
