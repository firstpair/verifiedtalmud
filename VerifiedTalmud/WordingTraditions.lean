import VerifiedTalmud.Catalog

namespace Talmud.WordingTraditions
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 8:6:10.
MODELING: Compare the initial disputed consonants in three separate examples. Flags denote aleph rather than ayin. Test recoverability of a reading from a partial witness without making a legal distinction. -/

def first (p : Person) (lampAleph : Prop) (townAleph : Prop) (festivalAleph : Prop) := p=rav ∧ lampAleph ∧ townAleph ∧ ¬festivalAleph

def second (p : Person) (lampAleph : Prop) (townAleph : Prop) (festivalAleph : Prop) := p=«shmuel-(amora)» ∧ ¬lampAleph ∧ ¬townAleph ∧ festivalAleph

theorem predictingTheThird (lampAleph : Prop) (townAleph : Prop) (festivalAleph : Prop) : first rav lampAleph townAleph festivalAleph ∨ second «shmuel-(amora)» lampAleph townAleph festivalAleph → (lampAleph ↔ townAleph) ∧ (townAleph ↔ ¬festivalAleph) := by
  unfold first second at *
  grind

theorem mixedTransmission (lampAleph : Prop) (townAleph : Prop) (festivalAleph : Prop) : (lampAleph ↔ festivalAleph) → ¬first rav lampAleph townAleph festivalAleph ∧ ¬second «shmuel-(amora)» lampAleph townAleph festivalAleph := by
  unfold first second at *
  grind

end Talmud.WordingTraditions
