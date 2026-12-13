import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 2:5:2. Rabbi Yose ben Zimra distinguishes acceptance, oath and the wish for confirmation as uses of Amen.
MODEL: Test whether the mere response establishes an oath by allowing the three listed functions as alternatives. The later objection to a particular proof text is separate.
-/
namespace Talmud.AmenSpeechFunctions
open Catalog

def test (v : Person) (a o c : Prop) := v=«rebbi-yose-b-zemina» ∧ (a ∨ o ∨ c)

theorem criterion (a c : Prop) :
    (∀ o : Prop, test «rebbi-yose-b-zemina» a o c → o) ↔ ¬a ∧ ¬c := by
  simp [test]
  constructor
  · intro h
    specialize h False
    grind
  · grind

theorem boundary (a c : Prop) (h : test «rebbi-yose-b-zemina» a False c) :
    ¬test «rebbi-yose-b-zemina» a False False ↔ ¬a ∧ c := by
  simp [test] at * <;> grind

end Talmud.AmenSpeechFunctions
