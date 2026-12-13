import VerifiedTalmud.Catalog

namespace Talmud.CommunalStaffing
open Catalog

/- SOURCE: Yoma 26b:13–14.
MODELING: Sum the separate priest assignments for communal offerings, counting roles rather than distinct people across ceremonies. Do not impose these totals on individual offerings. -/

def roles (rams : Nat) (bulls : Nat) (total : Nat) := total=(5+3*2)*rams+(1+2+2+2+1+3+2+2+3*3)*bulls

theorem relativeCost (rams : Nat) (bulls : Nat) (total : Nat) : roles rams bulls total → total=11*(rams+bulls)+13*bulls := by
  unfold roles at *
  grind

theorem recoveringTheComposition (r : Nat) (b s c t : Nat) : roles r b t → roles s c t → r+b=s+c → r=s ∧ b=c := by
  unfold roles at *
  grind

end Talmud.CommunalStaffing
