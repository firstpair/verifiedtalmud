import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 72b:11-14. Two reports compare Rabbi Yoḥanan with Reish Lakish on the mistaken leftover portion.
MODEL: Fix Reish Lakish’s liability in this case. Compare the first inference from no mitzva with the alternative asking if inquiry was possible. Leave both reports open.
-/
namespace Talmud.MistakeAlternatives
open Catalog

def test (v : Person) (first noMitzva inquiry : Prop) := v=«rabbi-shimon-b-lakish» ∨ (v=«rabbi-yochanan-b-napacha» ∧ ((first ∧ noMitzva) ∨ (¬first ∧ inquiry)))

theorem criterion (m i : Prop) :
    (test «rabbi-yochanan-b-napacha» True m i ↔ test «rabbi-yochanan-b-napacha» False m i) ↔ (m ↔ i) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (m i : Prop) :
    (test «rabbi-shimon-b-lakish» True m i ∧ test «rabbi-yochanan-b-napacha» True m i ∧ ¬test «rabbi-yochanan-b-napacha» False m i) ↔ m ∧ ¬i := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MistakeAlternatives
