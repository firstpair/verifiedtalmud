import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 31b:10-11. Rabban Shimon ben Gamliel reports the single-witness rule in the name of Rabbi Shimon son of the deputy, and the Gemara tests a challenge by one person.
MODEL: Model the proposed difference only. Assume one favorable witness. Compare minimum challenger counts of one and two to defeat that witness. This does not endorse the proposal as the conclusion.
-/
namespace Talmud.SingleChallengerProposal
open Catalog

def test (v w : Person) (r : Prop) (c : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ w=«rabbi-shimon-b-the-assistant-chief-of-priests» ∧ ((r ∧ c<2) ∨ (¬r ∧ c<1))

theorem criterion (c : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» «rabbi-shimon-b-the-assistant-chief-of-priests» True c ∧ ¬test «rabban-shimon-b-gamliel-(ii)» «rabbi-shimon-b-the-assistant-chief-of-priests» False c ↔ c=1 := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-shimon-b-the-assistant-chief-of-priests»] at * <;> grind

theorem boundary (r : Prop) (c : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» «rabbi-shimon-b-the-assistant-chief-of-priests» r c) :
    ¬test «rabban-shimon-b-gamliel-(ii)» «rabbi-shimon-b-the-assistant-chief-of-priests» r (c+1) ↔ (r ↔ c=1) := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-shimon-b-the-assistant-chief-of-priests»] at * <;> grind

end Talmud.SingleChallengerProposal
