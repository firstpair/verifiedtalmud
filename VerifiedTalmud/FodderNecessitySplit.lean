import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 76a:4-5. Ravin’s revised report distinguishes ordinary feed from eating only under pressure.
MODEL: Fix the stated cow-mouthful measure and hold all other conditions constant. Compare ordinary suitability with fallback suitability in the cow case.
-/
namespace Talmud.FodderNecessitySplit
open Catalog

def test (v : Person) (o p : Prop) := o ∨ v=«rabbi-shimon-b-lakish» ∧ p

theorem criterion (o p : Prop) :
    test «rabbi-shimon-b-lakish» o p ∧ ¬test «rabbi-yochanan-b-napacha» o p ↔ ¬o ∧ p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (o p : Prop) (q : test «rabbi-shimon-b-lakish» o p) :
    (test «rabbi-yochanan-b-napacha» o p ↔ test «rabbi-shimon-b-lakish» o False) ∧ (¬o → p) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.FodderNecessitySplit
