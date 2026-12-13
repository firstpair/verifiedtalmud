import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 3:8:1-2. The fine is fixed while shame and loss vary, potentially in opposite directions.
MODEL: Compare additive assessments with nonnegative prior and current valuations. The fine is held constant.
-/
namespace Talmud.DignityCompensation
open Catalog

def award (fine shame prior current due : Nat) := current≤prior ∧ due+current=fine+shame+prior

theorem criterion (f s p c d : Nat) (g u t v : Nat) (h : award f s p c d) (k : award f g u t v) :
    d=v ↔ s+(p-c)=g+(u-t) := by
  simp [award] at * <;> grind

theorem boundary (f s p c d : Nat) (g u t v : Nat) (h : award f s p c d) (k : award f g u t v) (q : g<s) (n : d≤v) :
    p-c<u-t := by
  simp [award] at * <;> grind

end Talmud.DignityCompensation
