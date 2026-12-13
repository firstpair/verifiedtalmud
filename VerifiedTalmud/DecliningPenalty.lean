import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 65a:3-10. Rav’s rule receives a falling-market interpretation after objections about physical change and rising prices.
MODEL: Model double and fivefold totals as one original principal plus one or four trial-price units. Exclude changes to the animal and appreciation.
-/
namespace Talmud.DecliningPenalty
open Catalog

def award (v : Person) (p q extra : Nat) :=
  if v=«rav» then p+extra*q else (1+extra)*q

theorem commonGap (p q : Nat) (h : q≤p) :
    award «rav» p q 1 - 2*q = p-q ∧ award «rav» p q 4 - 5*q = p-q := by
  simp [award]; omega

theorem reconstruction (p q a b : Nat) (x : award «rav» p q 1=award «rav» a b 1) (y : award «rav» p q 4=award «rav» a b 4) :
    p=a ∧ q=b := by
  simp [award] at *; omega

end Talmud.DecliningPenalty
