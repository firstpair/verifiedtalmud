import VerifiedTalmud.Catalog

namespace Talmud.LeekAllowance
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 2:1:14.
MODELING: Test extending Rabbi Yehuda's odor-removal rationale to onions against both express concessions. Only these defenses and exceptions are represented. -/

def defense (p : Person) (removes : Prop) (sacred : Prop) (idolatrous : Prop) (onion : Prop) := p=«rabbi-yehudah-b-ilai» ∧ removes ∧ ¬(onion ∧ (sacred ∨ idolatrous))

theorem unblockedExtension (removes : Prop) (sacred : Prop) (idolatrous : Prop) (onion : Prop) : onion → removes → (defense «rabbi-yehudah-b-ilai» removes sacred idolatrous onion ↔ ¬sacred ∧ ¬idolatrous) := by
  unfold defense at *
  grind

theorem counterexampleToUnrestrictedExtension (removes : Prop) (sacred : Prop) (idolatrous : Prop) (onion : Prop) : removes → ¬defense «rabbi-yehudah-b-ilai» removes sacred idolatrous onion → onion ∧ (sacred ∨ idolatrous) := by
  unfold defense at *
  grind

end Talmud.LeekAllowance
