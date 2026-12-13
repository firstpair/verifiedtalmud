import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 84a:14. Reish Lakish compares his title before and after and Rabbi Yohanan replies by invoking a distinct spiritual benefit.
MODEL: Track the objection that there was no change in title and allow an independent benefit. Test whether the latter is ruled out by unchanged recognition. No comparison of personal merit is assumed.
-/
namespace Talmud.RecognitionAndBenefit
open Catalog

def test (v w : Person) (a b s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ (¬a ∧ b ∨ s)

theorem criterion (a b s : Prop) (h : a ↔ b) :
    (test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b s ↔ s) ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b False := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b s : Prop) :
    (test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b s ∧ ¬s) ↔ ¬a ∧ b ∧ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.RecognitionAndBenefit
