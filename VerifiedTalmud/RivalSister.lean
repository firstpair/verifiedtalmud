import VerifiedTalmud.Catalog

namespace Talmud.RivalSister
open Catalog

/- SOURCE: Yevamot 40b:27–31.
MODELING: Yosef’s inference from permission concerning the sister requires a bridge from equal status to equal restrictions. The proposed reply to Yohanan challenges that bridge. -/

def rivalSister (p : Person) (same : Prop) (bridge : Prop) (permitted : Prop) := p=«rav-yosef-b-chiyya» ∧ ((same ∧ bridge → ¬permitted))

theorem criterion (same : Prop) (bridge : Prop) (permitted : Prop) (h : rivalSister «rav-yosef-b-chiyya» same bridge permitted) (b : bridge) (p : permitted) : ¬same := by
  unfold rivalSister at *
  grind

theorem consequence (bridge : Prop) : rivalSister «rav-yosef-b-chiyya» True bridge True ↔ ¬bridge := by
  unfold rivalSister at *
  grind

end Talmud.RivalSister
