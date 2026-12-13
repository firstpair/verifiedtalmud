import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 24b:16-17. Rabbi Yohanan advises Rabbi Abbahu conditionally without adopting his interruption premise.
MODEL: The first name is the recipient, the second the teacher. Test restart when the recipient considers interruption required.
-/
namespace Talmud.InterruptedReadingAdvice
open Catalog

def test (v w : Person) (p r : Nat) (a : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ a ∧ 0<r ∧ r≤p

theorem criterion (p r : Nat) (h : 0<r) (a : p<r) (k : Nat) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» (p+k) r True ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» p r True ↔ r-p≤k := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p r : Nat) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» p r True ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» p r False ↔ 0<r ∧ r≤p := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.InterruptedReadingAdvice
