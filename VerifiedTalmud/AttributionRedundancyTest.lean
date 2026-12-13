import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 75b:1-5. The Gemara tests assigning Rabbi Akiva’s conclusion to Rabbi Yishmael by the need for a separate derivation.
MODEL: Let a be agreement on the child’s status, b the proposed implication to disqualification, and n the necessity of a separate proof. Test compatibility on the stated nonredundancy principle only.
-/
namespace Talmud.AttributionRedundancyTest
open Catalog

def test (v w : Person) (a b n : Prop) := v=«rabbi-yishmael-b-elisha» ∧ w=«rabbi-akiva» ∧ (¬(a ∧ b ∧ n))

theorem criterion (a b : Prop) :
    test «rabbi-yishmael-b-elisha» «rabbi-akiva» a b False ∧ ¬test «rabbi-yishmael-b-elisha» «rabbi-akiva» a b True ↔ a ∧ b := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (b n : Prop) :
    test «rabbi-yishmael-b-elisha» «rabbi-akiva» False b n ∧ ¬test «rabbi-yishmael-b-elisha» «rabbi-akiva» True b n ↔ b ∧ n := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.AttributionRedundancyTest
