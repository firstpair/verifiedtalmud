import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 65b:2-5. Rava moves from a vocal explanation to sight after the objection from Rabbi Yohanan’s classification of speech.
MODEL: Let r indicate reliance on voice for the witness distinction, a counting mouth movement as action, s reliance on sight instead and j imposing Rabbi Yohanan’s premise. Assume the two proposals exhaust this reconstruction.
-/
namespace Talmud.VocalActionRevision
open Catalog

def test (v w : Person) (r a s j : Prop) := v=«rava» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬(r ↔ s) ∧ (r → ¬a) ∧ (j → a))

theorem criterion (r a s : Prop) (q : test «rava» «rabbi-yochanan-b-napacha» r a s True) :
    s ∧ ¬r ∧ test «rava» «rabbi-yochanan-b-napacha» r a s False := by
  simp [test,«rava»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a j : Prop) :
    test «rava» «rabbi-yochanan-b-napacha» True a False j ∧ test «rava» «rabbi-yochanan-b-napacha» False a True j ↔ ¬a ∧ ¬j := by
  simp [test,«rava»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.VocalActionRevision
