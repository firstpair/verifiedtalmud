import VerifiedTalmud.Catalog

namespace Talmud.LogCircumference
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:11:7.
MODELING: Test the two possible denominators in Huna's reported majority condition, taking a local portion no larger than the whole. Do not resolve the final functional test. -/

def localTest (p : Person) (part : Nat) (extent : Nat) := p=«rav-huna» ∧ part<2*extent

def globalTest (p : Person) (whole : Nat) (extent : Nat) := p=«rav-huna» ∧ whole<2*extent

theorem oneDirectionOnly (part : Nat) (whole : Nat) (extent : Nat) : part≤whole → globalTest «rav-huna» whole extent → localTest «rav-huna» part extent := by
  unfold localTest globalTest at *
  grind

theorem ambiguityInterval (part : Nat) (whole : Nat) (extent : Nat) : localTest «rav-huna» part extent ∧ ¬globalTest «rav-huna» whole extent ↔ part<2*extent ∧ 2*extent≤whole := by
  unfold localTest globalTest at *
  grind

end Talmud.LogCircumference
