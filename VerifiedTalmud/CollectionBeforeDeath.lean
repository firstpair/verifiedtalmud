import VerifiedTalmud.Catalog

namespace Talmud.CollectionBeforeDeath
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:2:1.
MODELING: Assume a timely court appearance before maturity and before the father’s death. Distinguish the disputed uncollected awards from ordinary earnings and finds. Count only property passing to the brothers. -/

def inherited (p : Option Person) (collected openAwards earnings : Nat) :=
  collected + earnings + (if p=some «shimon-bar-yochai» then 0 else openAwards)

theorem difference (c o e : Nat) : inherited none c o e - inherited (some «shimon-bar-yochai») c o e = o := by
  simp [inherited] <;> omega

theorem shift (c o e n : Nat) (h : n≤o) : inherited none (c+n) (o-n) e = inherited none c o e ∧ inherited (some «shimon-bar-yochai») (c+n) (o-n) e = inherited (some «shimon-bar-yochai») c o e + n := by
  simp [inherited] <;> omega

end Talmud.CollectionBeforeDeath
