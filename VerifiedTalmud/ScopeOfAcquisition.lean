import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfAcquisition
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 4:1:4.
MODELING: Read Yohanan’s assertion of a common acquisition as agreement on at least one object. Preserve his subsequent distinction about the living animal. -/

def judah (p : Person) (living : Prop) (dead : Prop) := p=«rabbi-yehudah-b-ilai» ∧ living ∧ dead

def simeon (p : Person) (living : Prop) (dead : Prop) := p=«shimon-bar-yochai» ∧ ¬living ∧ dead

theorem sharedObject (living : Prop) (dead : Prop) : judah «rabbi-yehudah-b-ilai» living dead ∨ simeon «shimon-bar-yochai» living dead ↔ dead := by
  unfold judah simeon at *
  grind

theorem distinctProfiles (a : Prop) (b c d : Prop) : judah «rabbi-yehudah-b-ilai» a b → simeon «shimon-bar-yochai» c d → (b ↔ d) ∧ ¬(a ↔ c) := by
  unfold judah simeon at *
  grind

end Talmud.ScopeOfAcquisition
