import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:1:17. Levi bar Sisi’s proposed sixteenth case is tested against lawful marriage rather than mere legal effect.
MODEL: Compare counting a candidate by effective betrothal versus eligibility for marriage without transgression. Assume lawfulness implies effective betrothal in this comparison.
-/
namespace Talmud.SixteenthRelationProposal
open Catalog

def test (v w : Person) (e l p : Prop) (n : Nat) := v=«levi-b-sisi» ∧ w=«rabi» ∧ ((l → p) ∧ (((e ∧ p) ∨ (¬e ∧ l)) ∧ n=16 ∨ ¬((e ∧ p) ∨ (¬e ∧ l)) ∧ n=15))

theorem criterion (l p : Prop) :
    test «levi-b-sisi» «rabi» True l p 16 ∧ test «levi-b-sisi» «rabi» False l p 15 ↔ p ∧ ¬l := by
  simp [test,«levi-b-sisi»,«rabi»] at * <;> grind

theorem boundary (l p e : Prop) (n : Nat) (q : test «levi-b-sisi» «rabi» e l p n) :
    test «levi-b-sisi» «rabi» (¬e) l p n ↔ (l ↔ p) := by
  simp [test,«levi-b-sisi»,«rabi»] at * <;> grind

end Talmud.SixteenthRelationProposal
