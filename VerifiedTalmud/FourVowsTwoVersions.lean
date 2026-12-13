import VerifiedTalmud.Catalog

namespace Talmud.FourVowsTwoVersions
open Catalog

/- SOURCE: Nedarim 21b:3–4.
MODELING: Rav Yehuda reports a requirement for the four vows. Rav Yosef transmits a different report limiting the authority to dissolve to similar vows. Assume a member of the four resembles them. A request and authorization to grant it remain distinct. -/

def first (p : Person) (ofFour : Prop) (asks : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (ofFour → asks)

def second (p : Person) (resembles : Prop) (authorized : Prop) := p=«rav-yosef-b-chiyya» ∧ (authorized → resembles)

theorem objectionLeavesTheOtherVersionIntact (ofFour : Prop) (asks : Prop) (resembles : Prop) (authorized : Prop) : (ofFour → resembles) → ofFour → ¬asks → authorized → ¬first «rav-yehudah-b-yechezkel» ofFour asks ∧ second «rav-yosef-b-chiyya» resembles authorized := by
  unfold first second at *
  grind

theorem restrictionBeyondTheFour (ofFour : Prop) (asks : Prop) (resembles : Prop) (authorized : Prop) : (ofFour → resembles) → ¬resembles → authorized → first «rav-yehudah-b-yechezkel» ofFour asks ∧ ¬second «rav-yosef-b-chiyya» resembles authorized := by
  unfold first second at *
  grind

end Talmud.FourVowsTwoVersions
