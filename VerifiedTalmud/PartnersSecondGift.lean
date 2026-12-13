import VerifiedTalmud.Catalog

namespace Talmud.PartnersSecondGift
open Catalog
set_option autoImplicit false

def recognized (p : Person) (n : Nat) :=
  if p = «rabbi-eliezer-b-hyrcanus» then 2 * n else 0

def rabbis (shortfalls : Nat) := shortfalls

theorem gap (n s : Nat) (bound : s ≤ n) :
    recognized «rabbi-akiva» n ≤ rabbis s ∧ rabbis s ≤ recognized «rabbi-eliezer-b-hyrcanus» n / 2 := by
  simp [recognized, rabbis, show «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
  omega

theorem secondAgreement (n s : Nat) :
    (recognized «rabbi-eliezer-b-hyrcanus» n / 2 = rabbis s ↔ n = s) ∧
    (recognized «rabbi-akiva» n = rabbis s ↔ s = 0) := by
  simp [recognized, rabbis, show «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
  omega

end Talmud.PartnersSecondGift
