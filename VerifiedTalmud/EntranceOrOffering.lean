import VerifiedTalmud.Catalog

namespace Talmud.EntranceOrOffering
open Catalog

/- SOURCE: Nazir 45a:8–11.
MODELING: Take the location and offering readings as alternatives. Include Rabbi Yoshiya's a fortiori premise against an undignified act, also found in the bracketed version. -/

def choices (literal : Prop) (offering : Prop) := literal ∨ offering

def argument (literal : Prop) (disrespect : Prop) (stairsBar : Prop) := (literal → disrespect) ∧ (stairsBar → ¬disrespect)

theorem eliminatingLocation (literal : Prop) (offering : Prop) (disrespect : Prop) (stairsBar : Prop) : choices literal offering → argument literal disrespect stairsBar → stairsBar → offering ∧ ¬literal := by
  unfold choices argument at *
  grind

theorem costOfLiteralism (literal : Prop) (disrespect : Prop) (stairsBar : Prop) : argument literal disrespect stairsBar → literal → disrespect ∧ ¬stairsBar := by
  unfold argument at *
  grind

end Talmud.EntranceOrOffering
