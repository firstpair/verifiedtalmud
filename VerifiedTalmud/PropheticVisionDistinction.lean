import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 49b:7-10. The passage answers the apparent contradiction between Moses’ restriction and Isaiah’s reported vision by distinguishing modes of vision.
MODEL: Test the two claims about a living observer. Deny direct sight d and allow the stated vision through a mediated mode m. Model a reading e requiring direct sight for any vision as the challenged identification.
-/
namespace Talmud.PropheticVisionDistinction
open Catalog

def test (v w : Person) (d m e : Prop) := v=«moses» ∧ w=«isaiah» ∧ (¬d ∧ (d ∨ m) ∧ (e → d))

theorem criterion (d m : Prop) :
    test «moses» «isaiah» d m False ↔ ¬d ∧ m := by
  simp [test,«moses»,«isaiah»] at * <;> grind

theorem boundary (d e : Prop) :
    ¬test «moses» «isaiah» d False e ∧ (test «moses» «isaiah» d True e → ¬e) := by
  simp [test,«moses»,«isaiah»] at * <;> grind

end Talmud.PropheticVisionDistinction
