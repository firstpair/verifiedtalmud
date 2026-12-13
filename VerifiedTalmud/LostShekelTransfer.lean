import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 2:1:5. Rabbi Yohanan keeps responsibility until delivery. Resh Lakish invokes consecrated ownership wherever the coin is.
MODEL: Model transfer at separation or delivery on an ordered timeline, before later qualifications.
-/
namespace Talmud.LostShekelTransfer
open Catalog

def test (v : Person) (s d t : Nat) := s≤d ∧ (v=«rabbi-yochanan-b-napacha» ∧ t<d ∨ v=«rabbi-shimon-b-lakish» ∧ t<s)

theorem criterion (s d t : Nat) :
    test «rabbi-yochanan-b-napacha» s d t ∧ ¬test «rabbi-shimon-b-lakish» s d t ↔ s≤t ∧ t<d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (s d : Nat) (h : s≤d) :
    (test «rabbi-yochanan-b-napacha» s d s ↔ test «rabbi-shimon-b-lakish» s d s) ↔ s=d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.LostShekelTransfer
