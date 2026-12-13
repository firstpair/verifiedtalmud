import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:1:6. The discussion distinguishes diminishing wine volume from diminishing the number of drinkers. Compare 11:1:7 for Judah ben Keni.
MODEL: Given the attribution inferred for Yohanan, assign the remaining explanation to Eleazar. Test each proposed ground in isolation.
-/
namespace Talmud.WineDiminution
open Catalog

def objection (v : Person) (vol₀ vol₁ people₀ people₁ : Nat) :=
  if v = «rabbi-elazar-b-pedat» then vol₁ < vol₀ else people₁ < people₀

theorem alignment (a b c d : Nat) :
    objection «jehudah-b-keni» a b c d ↔ objection «rabbi-yochanan-b-napacha» a b c d := by
  simp [objection, «jehudah-b-keni», «rabbi-yochanan-b-napacha», «rabbi-elazar-b-pedat»]

theorem divergence (a b c d : Nat) :
    (objection «jehudah-b-keni» a b c d ∧ ¬ objection «rabbi-elazar-b-pedat» a b c d) ↔
    a ≤ b ∧ d < c := by
  simp [objection, «jehudah-b-keni», «rabbi-elazar-b-pedat»]
  omega

theorem hidden (a b c d : Nat) (h : b < a) (k : d < c) :
    objection «rabbi-yochanan-b-napacha» a b c d ∧ objection «rabbi-elazar-b-pedat» a b c d := by
  simp [objection, «rabbi-elazar-b-pedat», «rabbi-yochanan-b-napacha», h,k]

end Talmud.WineDiminution
