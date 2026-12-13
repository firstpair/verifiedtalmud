import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 66b:11-12. Rabbi Yohanan concludes that the public observes the first Passover despite impurity while Reish Lakish challenges that inference.
MODEL: Separate the common exclusion of communal deferral from the competing possibilities of first observance or no remedy. Reish Lakish supplies a counterreading, not a final rule.
-/
namespace Talmud.CommunityDeferralGap
open Catalog

def test (v : Person) (f s : Prop) := ¬s ∧ (v=«rabbi-yochanan-b-napacha» ∧ f ∨ v=«rabbi-shimon-b-lakish» ∧ ¬f)

theorem criterion (f s : Prop) :
    (test «rabbi-yochanan-b-napacha» f s ∨ test «rabbi-shimon-b-lakish» f s) ↔ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (f s : Prop) :
    (¬s ∧ (f ∨ s)) ↔ test «rabbi-yochanan-b-napacha» f s ∧ ¬test «rabbi-shimon-b-lakish» f s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.CommunityDeferralGap
