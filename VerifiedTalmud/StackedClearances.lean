import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 10a:6. Ḥisda and Rabba bar Rav Huna set four against Huna’s one and Shmuel’s ten at :5–7.
MODEL: Positive scales per handbreadth. Test only separation as a ground of disqualification.
-/
namespace Talmud.StackedClearances
open Catalog

def separate (v : Person) (u h : Nat) :=
  if v=«rav-huna» then u≤h else if v=«shmuel-(amora)» then 10*u≤h else 4*u≤h

theorem middle (u h : Nat) :
    (separate «rav-chisda» u h ∧ ¬separate «shmuel-(amora)» u h) ↔ 4*u≤h ∧ h<10*u := by
  simp [separate,«rav-chisda»,«shmuel-(amora)»,«rav-huna»]

theorem ordered (u h : Nat) :
    (separate «shmuel-(amora)» u h → separate «rabbah-b-rav-huna» u h) ∧ (separate «rav-chisda» u h → separate «rav-huna» u h) := by
  simp [separate,«rav-chisda»,«shmuel-(amora)»,«rav-huna»,«rabbah-b-rav-huna»]; omega

theorem consensus (u h : Nat) :
    (separate «shmuel-(amora)» u h ↔ separate «rav-huna» u h) ↔ h<u ∨ 10*u≤h := by
  simp [separate,«shmuel-(amora)»,«rav-huna»]; omega

end Talmud.StackedClearances
