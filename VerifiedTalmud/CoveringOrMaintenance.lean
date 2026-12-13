import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:1:6. Rabbi Yohanan infers covering while Resh Lakish suggests maintenance under Rabbi Akiva.
MODEL: Test whether the ploughing penalty can be explained by covering or by a prohibition of maintenance that also carries the penalty. The latter is questioned, not assumed.
-/
namespace Talmud.CoveringOrMaintenance
open Catalog

def test (v : Person) (c m p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ c ∨ v=«rabbi-shimon-b-lakish» ∧ m ∧ p

theorem criterion (c m p : Prop) (h : test «rabbi-yochanan-b-napacha» c m p ∨ test «rabbi-shimon-b-lakish» c m p) (q : ¬p) :
    c ∧ ¬test «rabbi-shimon-b-lakish» c m p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (m p : Prop) :
    ((test «rabbi-yochanan-b-napacha» False m p ∨ test «rabbi-shimon-b-lakish» False m p) ↔ m ∧ p) ∧ test «rabbi-yochanan-b-napacha» True m p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.CoveringOrMaintenance
