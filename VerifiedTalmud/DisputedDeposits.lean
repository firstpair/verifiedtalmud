import VerifiedTalmud.Catalog

namespace Talmud.DisputedDeposits
open Catalog

/- SOURCE: Bava Metzia 37a:5–6.
MODELING: For two depositors both claiming the higher amount, write the two deposits as a base and the base plus the disputed surplus. Withholding concerns the interim only. -/

def held (p : Option Person) (base surplus : Nat) :=
  if p=some «rabbi-yose-b-chalafta» then 2*base+surplus else surplus

theorem extra (b s : Nat) : held (some «rabbi-yose-b-chalafta») b s - held none b s = 2*b := by
  simp [held]

theorem boundary (b s : Nat) : held (some «rabbi-yose-b-chalafta») b s > 2*held none b s ↔ s<2*b := by
  simp [held]; omega

theorem recover (a b c d : Nat) : (held none a b = held none c d ∧ held (some «rabbi-yose-b-chalafta») a b = held (some «rabbi-yose-b-chalafta») c d) ↔ a=c ∧ b=d := by
  simp [held]; omega

end Talmud.DisputedDeposits
