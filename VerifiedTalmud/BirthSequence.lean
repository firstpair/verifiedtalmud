import VerifiedTalmud.Catalog

namespace Talmud.BirthSequence
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:8:1.
MODELING: Compare finality after halitzah or union, using zero prior acts to denote first position. Failure of the anonymous finality rule does not establish efficacy of every later act. -/

def finalAct (p : Person) (release : Prop) (prior : Nat) :=
 release ∨ prior=0 ∨ p=«rabbi-nehemiyah»

theorem gap (r : Prop) (n : Nat) : finalAct «rabbi-nehemiyah» r n ∧ ¬(r ∨ n=0) ↔ ¬r ∧ 0<n := by
  unfold finalAct at *
  grind

theorem shift (r : Prop) (n : Nat) : (finalAct «rabbi-nehemiyah» r 0 ↔ finalAct «rabbi-nehemiyah» r (n+1)) ∧ ((r ∨ n+1=0) ↔ r) := by
  unfold finalAct at *
  grind

end Talmud.BirthSequence
