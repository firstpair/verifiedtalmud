import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 70b:17. Rabbi Yose objects to the ownerless-food fallback on the road.
MODEL: Assume a genuine third-party gift when someone else is available. Restrict to the two routes described and exclude direct transfer.
-/
namespace Talmud.RoadsideGift
open Catalog

def test (v : Person) (third declaration : Prop) := third ∨ (v≠«rabbi-yose-b-chalafta» ∧ declaration)

theorem distinguish (t d : Prop) :
    (t ∨ d) ∧ ¬test «rabbi-yose-b-chalafta» t d ↔ ¬t ∧ d := by
  simp [test] at * <;> grind

theorem compensate (t d : Prop) :
    test «rabbi-yose-b-chalafta» t d ↔ (∀ x : Prop, t ∨ x) := by
  constructor
  · simp [test]; intro h x; exact Or.inl h
  · intro h; simpa [test] using h False

end Talmud.RoadsideGift
