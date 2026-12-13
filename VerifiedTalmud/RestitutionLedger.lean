import VerifiedTalmud.Catalog

namespace Talmud.RestitutionLedger
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:9:1–2.
MODELING: Yose the Galilean assigns principal and the extra fifth to the priests. Treat the assessed fifth as a separate amount and the offering as a separate destination. No choice of denominator. -/

def priests (p : Person) (capital extra offering : Nat) := if p=«rabbi-yose-hagelili» then capital+extra else capital+extra+offering

theorem rest (a b c : Nat) : a+b+c-priests «rabbi-yose-hagelili» a b c=c := by
  simp [priests]

theorem pool (a b c d e f : Nat) : priests «rabbi-yose-hagelili» a b c+priests «rabbi-yose-hagelili» d e f=priests «rabbi-yose-hagelili» (a+d) (b+e) (c+f) := by
  simp [priests]; omega

end Talmud.RestitutionLedger
