import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 58a:7. Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka matches teruma entitlement through the canopy to the corresponding alternative route.
MODEL: Model the reported equivalence, keeping all other qualifications fixed.
-/
namespace Talmud.CanopyEquivalence
open Catalog

def test (v : Person) (other canopy : Prop) := v=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (other ↔ canopy)

theorem unique (o a b : Prop) (h : test «rabbi-yishmael-b-yohanan-b-berokah» o a) (k : test «rabbi-yishmael-b-yohanan-b-berokah» o b) :
    a ↔ b := by
  simp [test] at * <;> grind

theorem joint (a b c d : Prop) (h : test «rabbi-yishmael-b-yohanan-b-berokah» a b) (k : test «rabbi-yishmael-b-yohanan-b-berokah» c d) :
    test «rabbi-yishmael-b-yohanan-b-berokah» (a ∧ c) (b ∧ d) ∧ test «rabbi-yishmael-b-yohanan-b-berokah» (a ∨ c) (b ∨ d) := by
  simp [test] at * <;> grind

end Talmud.CanopyEquivalence
