import VerifiedTalmud.Catalog

namespace Talmud.PermanentSale
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:9:3.
MODELING: Isolate tithe exemption by this acquisition only. Distinguish the consequences of a sale from the prohibition on selling. -/

def meir (p : Person) (sold : Prop) (exempt : Prop) := p=«rabbi-meir» ∧ (sold → ¬exempt)

def simeon (p : Person) (sold : Prop) (exempt : Prop) := p=«shimon-bar-yochai» ∧ (sold → exempt)

theorem commonGround (sold : Prop) (exempt : Prop) : meir «rabbi-meir» sold exempt ∧ simeon «shimon-bar-yochai» sold exempt ↔ ¬sold := by
  unfold meir simeon at *
  grind

theorem prohibitionInsufficient (sold : Prop) (exempt : Prop) : sold → (meir «rabbi-meir» sold exempt ↔ ¬simeon «shimon-bar-yochai» sold exempt) := by
  unfold meir simeon at *
  grind

end Talmud.PermanentSale
