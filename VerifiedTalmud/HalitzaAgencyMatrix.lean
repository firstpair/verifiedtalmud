import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 10b:6-12. Resh Lakish limits the change to the actual pair while Rabbi Yohanan invokes representation of brothers and co-wives.
MODEL: Track relief from the specified liability alone for the participating brother and woman versus other members, not permission to marry.
-/
namespace Talmud.HalitzaAgencyMatrix
open Catalog

def test (v : Person) (b u : Prop) := v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish» ∧ b ∧ u

theorem criterion (b u : Prop) :
    test «rabbi-yochanan-b-napacha» b u ∧ ¬test «rabbi-shimon-b-lakish» b u ↔ ¬b ∨ ¬u := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (b u : Prop) (h : ¬test «rabbi-shimon-b-lakish» b u) :
    test «rabbi-shimon-b-lakish» True u ∧ ¬test «rabbi-shimon-b-lakish» b True ↔ ¬b ∧ u := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.HalitzaAgencyMatrix
