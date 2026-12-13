import VerifiedTalmud.Catalog

namespace Talmud.BoothReports
open Catalog

/- SOURCE: Yoma 67a:3–4.
MODELING: Track Yosei’s ten mil and his son’s two-booth possibility. In the English reconstruction two groups can cover opposite ends of each internal gap by two mil apiece and the last booth covers the final leg alone. Assume appropriate eruv arrangements. -/

def covers (p : Person) (stations miles : Nat) :=
 p=«rabbi-yose-b-chalafta» ∧ miles=10 ∧ miles≤4*stations+2

theorem minimum (n : Nat) : covers «rabbi-yose-b-chalafta» n 10 ↔ 2≤n := by
  unfold covers at *
  grind

theorem tight (a b c : Nat) (h : a≤4) (k : b≤4) (j : c≤2) (t : covers «rabbi-yose-b-chalafta» 2 (a+b+c)) : a=4 ∧ b=4 ∧ c=2 := by
  unfold covers at *
  grind

theorem redundancy (r d : Nat) (h : covers «rabbi-yose-b-chalafta» 5 d) : (5*r+2≥d ∧ 2*r+2<d) ↔ r=2 ∨ r=3 := by
  unfold covers at *
  grind

end Talmud.BoothReports
