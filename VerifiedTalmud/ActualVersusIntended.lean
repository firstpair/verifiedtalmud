import VerifiedTalmud.Catalog

namespace Talmud.ActualVersusIntended
open Catalog

/- SOURCE: Zevachim 36a:16–17.
MODELING: Model the stated restriction on actual invalidation and the Gemara's proposed a fortiori step. Keep the two reports of Yehuda's view separate instead of claiming that both arguments are accepted. -/

def actual (p : Person) (atoned : Prop) (actualInvalid : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (actualInvalid → atoned)

def analogy (actualInvalid : Prop) (intentInvalid : Prop) := intentInvalid → actualInvalid

theorem necessaryConsequence (atoned : Prop) (actualInvalid : Prop) (intentInvalid : Prop) : actual «rabbi-yehudah-b-ilai» atoned actualInvalid → analogy actualInvalid intentInvalid → intentInvalid → atoned := by
  unfold actual analogy at *
  grind

theorem detectingTheBreak (atoned : Prop) (actualInvalid : Prop) (intentInvalid : Prop) : actual «rabbi-yehudah-b-ilai» atoned actualInvalid → ¬atoned → intentInvalid → ¬analogy actualInvalid intentInvalid ∧ ¬actualInvalid := by
  unfold actual analogy at *
  grind

end Talmud.ActualVersusIntended
