import VerifiedTalmud.Catalog

namespace Talmud.ExclusiveCitation
open Catalog

/- SOURCE: Temurah 33b:11.
MODELING: Test the objection to the school-of-Levi reading. If the wording is exhaustive it excludes Shimon's usual opponents. Otherwise naming Shimon need not deny their agreement. -/

def citation (p : Person) (shimon : Prop) (others : Prop) (exhaustive : Prop) := p=«shimon-bar-yochai» ∧ shimon ∧ (exhaustive → ¬others)

def joint (shimon : Prop) (others : Prop) := shimon ∧ others

theorem compatibilityPrice (shimon : Prop) (others : Prop) (exhaustive : Prop) : joint shimon others → (citation «shimon-bar-yochai» shimon others exhaustive ↔ ¬exhaustive) := by
  unfold citation joint at *
  grind

theorem whatANameProves (shimon : Prop) (exhaustive : Prop) : ¬exhaustive → (citation «shimon-bar-yochai» shimon True exhaustive ↔ citation «shimon-bar-yochai» shimon False exhaustive) := by
  unfold citation at *
  grind

end Talmud.ExclusiveCitation
