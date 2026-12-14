import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 71b:16-17. The cited sub-perutah liability of Rabbi Yohanan reported by Rabbi Hiyya bar Abba is used to argue for acquisition, and distress is proposed instead.
MODEL: Test acquisition and distress as candidate explanatory grounds. The argument assumes at least one of these two, without treating liability as a civil transfer rule.
-/
namespace Talmud.DistressAlternative
open Catalog

def test (v w : Person) (l a d : Prop) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (l → a ∨ d)

theorem criterion (l a d : Prop) (h : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» l a d) (q : l) :
    (¬a → d) ∧ (¬d → a) := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (l d : Prop) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» l True d ∧ test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» l False d ↔ ¬l ∨ d := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DistressAlternative
