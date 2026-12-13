import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 6:4:7. Neither a trellis nor enclosure on four sides alone exhausts Rabbi Yose’s prohibitions.
MODEL: Each proposed restriction on the prohibition requires its own feature whenever that restriction is imposed. The last two flags give the facts about the trellis and enclosure. Each example lacks the other feature.
-/
namespace Talmud.TrellisDualNeed
open Catalog

def test (v : Person) (t e a b : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((t → a) ∧ (e → b))

theorem criterion (t e : Prop) :
    test «rabbi-yose-b-chalafta» t e True False ∧ test «rabbi-yose-b-chalafta» t e False True ↔ ¬t ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-yose-b-chalafta» True False a b ∧ ¬test «rabbi-yose-b-chalafta» False True a b ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.TrellisDualNeed
