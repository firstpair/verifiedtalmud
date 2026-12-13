import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 29b:16-17. An inference assigns exemption to Rabbi Yohanan but the next passage brings a liability example.
MODEL: Model compatibility of the tentative attribution with the example. If the example belongs to the renunciation case s it must share the proposed liability l. Assume the example’s liability, leaving s open.
-/
namespace Talmud.RenouncedHazardChallenge
open Catalog

def test (v : Person) (s l : Prop) := (v=«rabbi-elazar-b-pedat» ∧ l ∨ v=«rabbi-yochanan-b-napacha» ∧ ¬l) ∧ (s → l)

theorem criterion (s : Prop) :
    (test «rabbi-elazar-b-pedat» s True ∧ test «rabbi-yochanan-b-napacha» s False) ↔ ¬s := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s l : Prop) (q : test «rabbi-elazar-b-pedat» s l ∨ test «rabbi-yochanan-b-napacha» s l) (h : s) :
    l ∧ test «rabbi-elazar-b-pedat» s l ∧ ¬test «rabbi-yochanan-b-napacha» s l := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RenouncedHazardChallenge
