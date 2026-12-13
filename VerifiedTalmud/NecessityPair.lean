import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 75a:11-14. After reversing the report the Gemara explains why Rav’s view must be taught twice.
MODEL: Represent the two proposed grounds for uncertainty by a favorable majority and attribution to the betrothed. Compare the single-ground possibilities, not personal status.
-/
namespace Talmud.NecessityPair
open Catalog

def test (v : Person) (majority betrothed relyMajority relyPartner : Prop) := v=«rav» ∧ ((majority ∧ relyMajority) ∨ (betrothed ∧ relyPartner))

theorem both (m b : Prop) :
    test «rav» True False m b ∧ test «rav» False True m b ↔ m ∧ b := by
  simp [test] at * <;> grind

theorem mixed (m b : Prop) :
    test «rav» True True m b ∧ ¬test «rav» True False m b ↔ ¬m ∧ b := by
  simp [test] at * <;> grind

end Talmud.NecessityPair
