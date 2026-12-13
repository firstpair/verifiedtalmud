import VerifiedTalmud.Catalog

namespace Talmud.DemaiClaim
open Catalog

/- SOURCE: Sotah 48a:3–5.
MODELING: Under Yohanan the High Priest’s ordinance compare separation of first tithe on purchase with compulsory transfer of the claimant’s monetary share. Exclude the separate priestly share. -/

def setAside (p : Person) (doubtful : Prop) := p=«yochanan-the-high-priest» ∧ doubtful

def enforceable (p : Person) (doubtful : Prop) (proved : Prop) := p=«yochanan-the-high-priest» ∧ doubtful ∧ proved

theorem separationWithoutTransfer (doubtful : Prop) (proved : Prop) : setAside «yochanan-the-high-priest» doubtful ∧ ¬enforceable «yochanan-the-high-priest» doubtful proved ↔ doubtful ∧ ¬proved := by
  unfold setAside enforceable at *
  grind

theorem noConverseGap (doubtful : Prop) (proved : Prop) : enforceable «yochanan-the-high-priest» doubtful proved → setAside «yochanan-the-high-priest» doubtful := by
  unfold setAside enforceable at *
  grind

end Talmud.DemaiClaim
