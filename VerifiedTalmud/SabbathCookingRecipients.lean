import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 71a:17. Rabbi Yohanan HaSandlar distinguishes accidental cooking for others after Sabbath from intentional cooking.
MODEL: Test only the permission in the cited ruling with separate temporal, actor and intent conditions.
-/
namespace Talmud.SabbathCookingRecipients
open Catalog

def test (v : Person) (i o a : Prop) := v=«rabbi-yohanan-hasandlar» ∧ (¬i ∧ o ∧ a)

theorem criterion (i o a : Prop) :
    test «rabbi-yohanan-hasandlar» i o True ∧ ¬test «rabbi-yohanan-hasandlar» i o a ↔ ¬i ∧ o ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (i o a : Prop) :
    ¬test «rabbi-yohanan-hasandlar» False o a ∧ ¬test «rabbi-yohanan-hasandlar» i True a ∧ a ↔ a ∧ i ∧ ¬o := by
  simp [test] at * <;> grind

end Talmud.SabbathCookingRecipients
