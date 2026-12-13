import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:5:3. Resh Lakish’s objection assumes the treasurer is another person. Rabbi Yohanan treats the treasurer as owner.
MODEL: Compare consequences for the proposed exemption under alternative classifications, holding the order of events fixed.
-/
namespace Talmud.TreasurerOwnershipReply
open Catalog

def test (v : Person) (o e : Prop) := v=«rabbi-shimon-b-lakish» ∧ ¬o ∧ ¬e ∨ v=«rabbi-yochanan-b-napacha» ∧ o ∧ e

theorem criterion (o e : Prop) :
    (test «rabbi-shimon-b-lakish» o e ∨ test «rabbi-yochanan-b-napacha» o e) ↔ (o ↔ e) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (o e : Prop) :
    test «rabbi-shimon-b-lakish» o e ↔ test «rabbi-yochanan-b-napacha» (¬o) (¬e) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TreasurerOwnershipReply
