import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 9b:2-5. Rav Pappa’s account of Rabbi Yohanan is tested against a three-event report assigned to the alternative view.
MODEL: Compare only the two mixed triples. Under the alternative night is premature and two daylight events are needed, under the proposed reading all count.
-/
namespace Talmud.NightDayThreeEvents
open Catalog

def test (v w : Person) (a : Prop) (n d : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rav-pappa» ∧ (0<n ∧ 0<d ∧ n+d=3 ∧ (a ∨ 2≤d))

theorem criterion (n d : Nat) :
    test «rabbi-yochanan-b-napacha» «rav-pappa» True n d ∧ ¬test «rabbi-yochanan-b-napacha» «rav-pappa» False n d ↔ n=2 ∧ d=1 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-pappa»] at * <;> grind

theorem boundary (n d : Nat) (q : test «rabbi-yochanan-b-napacha» «rav-pappa» False n d) :
    test «rabbi-yochanan-b-napacha» «rav-pappa» True d n ∧ ¬test «rabbi-yochanan-b-napacha» «rav-pappa» False d n ∧ d=n+1 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-pappa»] at * <;> grind

end Talmud.NightDayThreeEvents
