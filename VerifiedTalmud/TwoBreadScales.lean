import VerifiedTalmud.Catalog

namespace Talmud.TwoBreadScales
open Catalog

/- SOURCE: Menachot 77a:1–2.
MODELING: Use equal flour allocations for the two classes. Generalize the stated per-loaf amounts to any number of complete batches. Plain counts all three unleavened kinds together. -/

def desert (tenths : Nat) (leavened : Nat) (plain : Nat) := leavened=tenths ∧ plain=3*tenths

def city (kav : Nat) (leavened : Nat) (plain : Nat) := 3*leavened=2*kav ∧ plain=2*kav

theorem scaleConversion (tenths : Nat) (kav : Nat) (leavened : Nat) (plain : Nat) : desert tenths leavened plain → (city kav leavened plain ↔ 3*tenths=2*kav) := by
  unfold desert city at *
  grind

theorem equalKinds (leavened : Nat) (plain : Nat) : city 15 leavened plain → plain=3*leavened ∧ leavened=10 ∧ plain=30 := by
  unfold city at *
  grind

end Talmud.TwoBreadScales
