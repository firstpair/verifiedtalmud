import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 29a:8-9. Rabbi Eliezer argues from prior fitness against later invalidation. Rabbi Akiva points to an earlier presumption undone by a later event.
MODEL: Compare the proposed general principle with the form of the counterexample. Do not transport an actual ruling between domains.
-/
namespace Talmud.RetroactiveChallenge
open Catalog

def test (v : Person) (prior later : Prop) := if v=«rabbi-eliezer-b-hyrcanus» then prior → later else prior ∧ ¬later

theorem obstruction (p l : Prop) :
    test «rabbi-akiva» p l ↔ ¬test «rabbi-eliezer-b-hyrcanus» p l := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem chain (a b c : Prop) (h : test «rabbi-akiva» a c) :
    test «rabbi-akiva» a b ∨ test «rabbi-akiva» b c := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.RetroactiveChallenge
