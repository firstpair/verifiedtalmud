import VerifiedTalmud.Catalog

namespace Talmud.ThirdEstimate
open Catalog

/- SOURCE: Bava Batra 107b:3–5.
MODELING: Huna endorses the one-third estimate challenged by Ashi. Use three times the estimate for an interval from low to high, as for eighty and one hundred twenty. -/

def thirdEstimate (p : Person) (lo : Nat) (hi : Nat) (triple : Nat) := p=«rav-huna» ∧ (triple=2*lo+hi)

theorem criterion (lo : Nat) (hi : Nat) (triple : Nat) (h : thirdEstimate «rav-huna» lo hi triple) (a : lo=80) (b : hi=120) : triple=280 ∧ triple<3*100 := by
  unfold thirdEstimate at *
  grind

theorem consequence (lo : Nat) (hi : Nat) (triple : Nat) (h : thirdEstimate «rav-huna» lo hi triple) (k : lo≤hi) : 3*hi-triple=2*(triple-3*lo) := by
  unfold thirdEstimate at *
  grind

end Talmud.ThirdEstimate
