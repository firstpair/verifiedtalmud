import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:9:7. Zeira reads a conjunction as additive. Abba bar Zemina tests the inference using another conjunction.
MODEL: Formalize the objection to a rule depending only on the presence of a conjunction. Do not assume the fish example must receive a restrictive reading.
-/
namespace Talmud.ConjunctionChallenge
open Catalog

def reading (v : Person) (sun fish : Prop) :=
  v=«rav-zera» ∧ sun ∧ (sun ↔ fish)

def test (v : Person) (sun fish : Prop) :=
  v=«rebbi-abba-b-zamina» ∧ sun ∧ ¬fish

theorem challenge (s f : Prop) (h : test «rebbi-abba-b-zamina» s f) :
    ¬ reading «rav-zera» s f := by
  simp [reading,test] at *; grind

theorem repair (s : Prop) (h : s) :
    (∃ f, reading «rav-zera» s f ∧ ¬test «rebbi-abba-b-zamina» s f) ∧
    ∀ f, reading «rav-zera» s f → f := by
  exact ⟨⟨True,by simp [reading,h],by simp [test]⟩,fun _ w => w.2.2.mp h⟩

end Talmud.ConjunctionChallenge
