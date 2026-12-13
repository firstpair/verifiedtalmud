import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 62a:13. Yoḥanan invokes the biblical patronymic. Resh Lakish concedes lineage before conversion but rejects continuity.
MODEL: Test the proposed use of a prior lineage for a later inference only. Distinguish initial recognition from retention after conversion.
-/
namespace Talmud.ConvertedLineagePremise
open Catalog

def test (v : Person) (prior converted : Prop) := prior ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish» ∧ ¬converted)

theorem criterion (p c : Prop) :
    test «rabbi-yochanan-b-napacha» p c ∧ ¬test «rabbi-shimon-b-lakish» p c ↔ p ∧ c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (p : Prop) :
    (∀ c : Prop, test «rabbi-yochanan-b-napacha» p c ↔ test «rabbi-shimon-b-lakish» p c) ↔ ¬p := by
  constructor
  · intro h
    simpa [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] using h True
  · intro h c
    simp [test,h]

end Talmud.ConvertedLineagePremise
