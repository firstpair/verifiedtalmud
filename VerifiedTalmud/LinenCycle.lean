import VerifiedTalmud.Catalog

namespace Talmud.LinenCycle
open Catalog

/- SOURCE: Shabbat 140b:12.
MODELING: Model Hisda’s thirty-day laundry schedule across twelve months of unspecified length. Count first wash after thirty days including a wash precisely at the endpoint. -/

def washes (p : Person) (days : Nat) := if p=«rav-chisda» then days/30 else 0

theorem rangeCount (n : Nat) (h : 12*29≤n) (k : n≤12*30) : washes «rav-chisda» n=11 ∨ washes «rav-chisda» n=12 := by
  simp [washes]; omega

theorem edge (short : Nat) (h : short≤12) : washes «rav-chisda» (360-short)=12 ↔ short=0 := by
  simp [washes]; omega

end Talmud.LinenCycle
