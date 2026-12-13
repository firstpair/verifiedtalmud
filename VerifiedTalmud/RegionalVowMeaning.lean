import VerifiedTalmud.Catalog

namespace Talmud.RegionalVowMeaning
open Catalog

/- SOURCE: Nedarim 19a:12.
MODELING: Compare Rabbi Yehuda's cited regional outcome with the challenged general rule against entering uncertainty. Limit to the two locations and the unqualified term. -/

def regions (p : Person) (recognizes : Prop) (barred : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (barred ↔ recognizes)

def avoidance (recognizes : Prop) (barred : Prop) (avoidsDoubt : Prop) := avoidsDoubt ∧ recognizes → ¬barred

theorem whereTensionAppears (recognizes : Prop) (barred : Prop) (avoidsDoubt : Prop) : regions «rabbi-yehudah-b-ilai» recognizes barred → (¬avoidance recognizes barred avoidsDoubt ↔ avoidsDoubt ∧ recognizes) := by
  unfold regions avoidance at *
  grind

theorem convergentPermission (recognizes : Prop) (barred : Prop) (avoidsDoubt : Prop) : avoidsDoubt → (regions «rabbi-yehudah-b-ilai» recognizes barred ∧ avoidance recognizes barred avoidsDoubt ↔ ¬recognizes ∧ ¬barred) := by
  unfold regions avoidance at *
  grind

end Talmud.RegionalVowMeaning
