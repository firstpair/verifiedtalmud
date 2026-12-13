import VerifiedTalmud.Catalog

namespace Talmud.PermanentNazirDoubt
open Catalog

/- SOURCE: Nedarim 19b:2–4.
MODELING: Rava answers the permanent-vow objection with an intermediate relief unavailable under doubt. Compare loss of a final endpoint and loss of a partial relief, without classifying the later Samson case. -/

def endGap (definiteEnd : Prop) (doubtEnd : Prop) := definiteEnd ∧ ¬doubtEnd

def strictGap (p : Person) (definiteEnd : Prop) (doubtEnd : Prop) (definiteRelief : Prop) (doubtRelief : Prop) := p=rava ∧ ((definiteEnd ∧ ¬doubtEnd) ∨ (definiteRelief ∧ ¬doubtRelief))

theorem permanentCase (definiteEnd : Prop) (doubtEnd : Prop) (definiteRelief : Prop) (doubtRelief : Prop) : ¬definiteEnd → (strictGap rava definiteEnd doubtEnd definiteRelief doubtRelief ↔ definiteRelief ∧ ¬doubtRelief) := by
  unfold strictGap at *
  grind

theorem roleOfTheSecondConsideration (definiteEnd : Prop) (doubtEnd : Prop) (definiteRelief : Prop) (doubtRelief : Prop) : (definiteRelief ↔ doubtRelief) → (strictGap rava definiteEnd doubtEnd definiteRelief doubtRelief ↔ endGap definiteEnd doubtEnd) := by
  unfold endGap strictGap at *
  grind

end Talmud.PermanentNazirDoubt
