import VerifiedTalmud.Catalog

namespace Talmud.LienRelease
open Catalog

/- SOURCE: Nedarim 86b:2–3.
MODELING: Rava lists three sufficient grounds for displacing a lien. Test only this list and do not assume that the events can all happen to one asset. -/

def displaced (p : Person) (sacred : Prop) (leaven : Prop) (freed : Prop) := p=rava ∧ (sacred ∨ leaven ∨ freed)

theorem criterion (sacred : Prop) (leaven : Prop) (freed : Prop) : displaced rava sacred leaven freed ∧ ¬displaced rava False leaven freed ↔ sacred ∧ ¬leaven ∧ ¬freed := by
  unfold displaced at *
  grind

theorem consequence (sacred : Prop) (leaven : Prop) (freed : Prop) : ¬displaced rava sacred leaven freed ↔ ¬sacred ∧ ¬leaven ∧ ¬freed := by
  unfold displaced at *
  grind

end Talmud.LienRelease
