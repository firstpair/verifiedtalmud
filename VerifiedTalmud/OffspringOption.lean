import VerifiedTalmud.Catalog

namespace Talmud.OffspringOption
open Catalog

/- SOURCE: Menachot 81a:8–9.
MODELING: Reconstruct the objection to Ashi’s use of Johanan. Consider just reservation and consecrated growth as alternative sufficient explanations of the option, without assigning either explanation to Johanan. -/

def report (p : Person) (available : Prop) := p=«rabbi-yochanan-b-napacha» ∧ available

def options (reserve : Prop) (growth : Prop) (available : Prop) := available ↔ reserve ∨ growth

theorem failureOfNecessity (reserve : Prop) (growth : Prop) (available : Prop) : options reserve growth available → (report «rabbi-yochanan-b-napacha» available ∧ ¬reserve ↔ growth ∧ ¬reserve) := by
  unfold report options at *
  grind

theorem extraPremise (reserve : Prop) (growth : Prop) (available : Prop) : options reserve growth available → ¬growth → (report «rabbi-yochanan-b-napacha» available ↔ reserve) := by
  unfold report options at *
  grind

end Talmud.OffspringOption
