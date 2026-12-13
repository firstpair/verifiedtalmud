import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 24a:17. Eliezer answers the objection from the flocks of Kedar by invoking future conversion.
MODEL: Restrict attention to the supplier objection. A supplier qualifies if already eligible or converted by the time of presentation. No date is supplied.
-/
namespace Talmud.FutureFlocks
open Catalog

def test (v : Person) (already : Prop) (conversion gift : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (already ∨ conversion≤gift)

theorem criterion (a : Prop) (c f g : Nat) (_h : f<g) :
    ¬test «rabbi-eliezer-b-hyrcanus» a c f ∧ test «rabbi-eliezer-b-hyrcanus» a c g ↔ ¬a ∧ f<c ∧ c≤g := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) (c f g : Nat) (_h : test «rabbi-eliezer-b-hyrcanus» a c f) (_k : f<c) :
    test «rabbi-eliezer-b-hyrcanus» a c g := by
  simp [test] at * <;> grind

end Talmud.FutureFlocks
