import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 8:6:4. Rabbi Abbahu corrects his report before Rabbi Yohanan by replacing the owner’s accusation with witness testimony.
MODEL: Track support in the uncertain-response case in the first and corrected versions. Failure of the corrected report to cover a case is not exoneration.
-/
namespace Talmud.UncertainOxEvidence
open Catalog

def test (v w : Person) (q i a t : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (i ∧ (q ∧ a ∨ ¬q ∧ t))

theorem criterion (i a t : Prop) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» True i a t ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» False i a t ↔ i ∧ a ∧ ¬t := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (i a t : Prop) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» False i a t) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» False i (¬a) t ∧ (¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» True i a t ↔ ¬a) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.UncertainOxEvidence
