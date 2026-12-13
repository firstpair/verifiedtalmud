import VerifiedTalmud.Catalog

namespace Talmud.VineGeometry
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 4:3:1–2.
MODELING: Use the two schools without identifying them with their founders. Count disjoint central and interval examples. Keep the fifth vine in the interval conditional. -/

def firstSchool (middle gaps close : Nat) := 5*middle+4*gaps+close
def secondSchool (middle gaps : Nat) := (3+3)*middle+(4+2)*gaps

theorem gap (a b c : Nat) (h : c≤b) : a+b≤secondSchool a b-firstSchool a b c ∧ secondSchool a b-firstSchool a b c≤a+2*b := by
  unfold firstSchool secondSchool at *
  grind

theorem sharp (a b c : Nat) (h : c≤b) : secondSchool a b-firstSchool a b c=a+b ↔ c=b := by
  unfold firstSchool secondSchool at *
  grind

end Talmud.VineGeometry
