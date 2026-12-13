import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:2:3. The hypothetical exchange compares festival labor and rest restrictions, then distinguishes Passover by its penalty.
MODEL: Represent a counterexample to unrestricted transfer from permitted labor, with a potential added requirement of severity. Neither reply is presented as spoken fact.
-/
namespace Talmud.FestivalAnalogyChallenge
open Catalog

def test (v w : Person) (l r s : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ (l ∧ ¬r ∧ ¬s)

theorem criterion (l r s : Prop) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» l r s) :
    ¬(l → r) ∧ (l ∧ s → r) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (l r s : Prop) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» l r s) (x : Prop) :
    (l ∧ x → r) ↔ ¬x := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.FestivalAnalogyChallenge
