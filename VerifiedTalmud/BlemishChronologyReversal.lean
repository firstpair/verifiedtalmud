import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 33a:18-19. The replies for Rabbi Yohanan and Reish Lakish distinguish a prior blemish from consecration first with dissent.
MODEL: Use strictly ordered events and the second reply’s assertion that Rabbi Shimon does dispute the case. No decision about simultaneous events.
-/
namespace Talmud.BlemishChronologyReversal
open Catalog

def test (v : Person) (d : Prop) (b c : Nat) := v=«rabbi-yochanan-b-napacha» ∧ b<c ∨ v=«rabbi-shimon-b-lakish» ∧ c<b ∧ d

theorem criterion (b c : Nat) :
    ¬test «rabbi-yochanan-b-napacha» True b c ∧ ¬test «rabbi-shimon-b-lakish» True b c ↔ b=c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (b c : Nat) :
    ¬test «rabbi-yochanan-b-napacha» False b c ∧ test «rabbi-shimon-b-lakish» True b c ∧ ¬test «rabbi-shimon-b-lakish» False b c ↔ c<b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.BlemishChronologyReversal
