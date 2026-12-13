import VerifiedTalmud.Catalog

namespace Talmud.TownAndField
open Catalog

/- SOURCE: Bava Metzia 107a:11–13.
MODELING: Rav Yehuda warns against nearby land, while the students report proximity as a blessing from Rav. Test the distinction between proximity and actual observation of standing crops. -/

def blessing (p : Person) (near : Prop) := p=rav ∧ near

def concern (standing : Prop) (observer : Prop) := standing ∧ observer

theorem proximityWithoutIncident (near : Prop) (standing : Prop) (observer : Prop) : blessing rav near → (¬concern standing observer ↔ ¬standing ∨ ¬observer) := by
  unfold blessing concern at *
  grind

theorem missingBridge (near : Prop) (standing : Prop) (observer : Prop) : near → standing → ((blessing rav near ↔ concern standing observer) ↔ observer) := by
  unfold blessing concern at *
  grind

end Talmud.TownAndField
