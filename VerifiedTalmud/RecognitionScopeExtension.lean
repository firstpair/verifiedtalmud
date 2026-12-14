import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 78b:9-10. Rabbi Yehuda extends paternal recognition from the firstborn to the additional declarations about priestly standing.
MODEL: Assume authority for the firstborn case and test the extension to the two additional declarations. The challenge to the Sages’ reading is left open.
-/
namespace Talmud.RecognitionScopeExtension
open Catalog

def test (v : Person) (e f d : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((f ∨ e ∧ d))

theorem criterion (f d : Prop) :
    test «rabbi-yehudah-b-ilai» True f d ∧ ¬test «rabbi-yehudah-b-ilai» False f d ↔ ¬f ∧ d := by
  simp [test] at * <;> grind

theorem boundary (e f d : Prop) (h : test «rabbi-yehudah-b-ilai» e f d) :
    test «rabbi-yehudah-b-ilai» (¬e) f d ↔ f := by
  simp [test] at * <;> grind

end Talmud.RecognitionScopeExtension
