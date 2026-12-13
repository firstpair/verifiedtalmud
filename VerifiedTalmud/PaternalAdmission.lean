import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 47a:2-4. Rabbi Yoḥanan distinguishes a craftsman’s or sharecropper’s son from a robber’s son.
MODEL: Restrict to reliance on the father’s possession supported by the former owner’s admission, excluding an independent title.
-/
namespace Talmud.PaternalAdmission
open Catalog

def test (v : Person) (admitted coercion : Prop) := v=«rabbi-yochanan-b-napacha» ∧ admitted ∧ ¬coercion

theorem difference (a p q : Prop) :
    test «rabbi-yochanan-b-napacha» a p ∧ ¬test «rabbi-yochanan-b-napacha» a q ↔ a ∧ ¬p ∧ q := by
  simp [test] at * <;> grind

theorem pool (a b c : Prop) :
    test «rabbi-yochanan-b-napacha» a c ∨ test «rabbi-yochanan-b-napacha» b c ↔ test «rabbi-yochanan-b-napacha» (a ∨ b) c := by
  simp [test] at * <;> grind

end Talmud.PaternalAdmission
