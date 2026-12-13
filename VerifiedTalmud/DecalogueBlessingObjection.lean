import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:5:4. Resh Lakish infers nonessential blessings while Rabbi Abba questions whether the Decalogue belongs to the Shema itself.
MODEL: Given the single initial blessing, distinguish a separate recitation from an integrated one. A valid reading with no applicable blessing would defeat necessity.
-/
namespace Talmud.DecalogueBlessingObjection
open Catalog

def test (v : Person) (i n : Prop) := (v=«rabbi-shimon-b-lakish» ∧ ¬n) ∨ (v=«rabbi-abba» ∧ (n → i))

theorem criterion (i n : Prop) :
    test «rabbi-abba» i n ∧ ¬test «rabbi-shimon-b-lakish» i n ↔ i ∧ n := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-abba»] at * <;> grind

theorem boundary (i n : Prop) (_q : test «rabbi-abba» i n) :
    test «rabbi-shimon-b-lakish» i n ↔ test «rabbi-abba» False n := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-abba»] at * <;> grind

end Talmud.DecalogueBlessingObjection
