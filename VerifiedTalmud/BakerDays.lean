import VerifiedTalmud.Catalog

namespace Talmud.BakerDays
open Catalog

/- SOURCE: Jerusalem Talmud Demai 5:3:1.
MODELING: Restrict to the mixed purchases discussed. Contrast Meir, Judah and Simeon’s intermediate response between hallah and heave of tithe. -/

def meir (p : Person) (allowed : Prop) := p=«rabbi-meir» ∧ allowed

def judah (p : Person) (allowed : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬allowed

def simeon (p : Person) (challah : Prop) (allowed : Prop) := p=«shimon-bar-yochai» ∧ (allowed ↔ challah)

theorem alignment (challah : Prop) (allowed : Prop) : simeon «shimon-bar-yochai» challah allowed → (meir «rabbi-meir» allowed ↔ challah) ∧ (judah «rabbi-yehudah-b-ilai» allowed ↔ ¬challah) := by
  unfold meir judah simeon at *
  grind

theorem noUniformAnswer (allowed : Prop) : (meir «rabbi-meir» allowed ∨ judah «rabbi-yehudah-b-ilai» allowed) ∧ ¬(simeon «shimon-bar-yochai» True allowed ∧ simeon «shimon-bar-yochai» False allowed) := by
  unfold meir judah simeon at *
  grind

end Talmud.BakerDays
