import VerifiedTalmud.Catalog

namespace Talmud.ReservedLand
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 9:6:1.
MODELING: The deed omits the donor’s illness and the parties disagree. Under Meir the donor must establish illness. Under the Sages whoever seeks recovery must prove the claim. Model the resulting default when no proof is forthcoming. Keep the reserved land exception separate. -/

def donorWins (p : Option Person) (retained proof holds : Prop) :=
  ¬retained ∧ (proof ∨ (p=none ∧ holds))

theorem split (r e h : Prop) :
    (donorWins none r e h ∧ ¬donorWins (some «rabbi-meir») r e h) ↔
    ¬r ∧ ¬e ∧ h := by
  unfold donorWins
  grind

theorem significant (r h : Prop) :
    (∀ e, donorWins none r e h ↔ donorWins (some «rabbi-meir») r e h) ↔ r ∨ ¬h := by
  constructor
  · intro f
    have x := f False
    unfold donorWins at *
    grind
  · unfold donorWins
    grind

end Talmud.ReservedLand
