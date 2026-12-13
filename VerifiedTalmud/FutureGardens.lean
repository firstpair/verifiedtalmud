import VerifiedTalmud.Catalog

namespace Talmud.FutureGardens
open Catalog

/- SOURCE: Bava Batra 75b:9–10.
MODELING: Take Reish Lakish’s comparison with prosperous Tzippori and Yose’s market count as a figurative scale. Use the numerical multipliers parametrically. No literal prediction or historical census is inferred. -/

def scale (p : Person) (a b c d : Nat) :=
  if p=«rabbi-shimon-b-lakish» then 1000*(a+b+c)+1002*d else 0
def markets (p : Person) (units : Nat) := if p=«rabbi-yose-b-chalafta» then 180000*units else 0

theorem excess (a b c d : Nat) : scale «rabbi-shimon-b-lakish» a b c d - 1000*(a+b+c+d) = 2*d := by
  simp [scale]; omega

theorem transfer (a b c d : Nat) : markets «rabbi-yose-b-chalafta» (scale «rabbi-shimon-b-lakish» a b c (d+1)) = markets «rabbi-yose-b-chalafta» (scale «rabbi-shimon-b-lakish» a (b+1) c d) + 360000 := by
  simp [scale,markets]; omega

end Talmud.FutureGardens
