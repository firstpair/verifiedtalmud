import VerifiedTalmud.Catalog

namespace Talmud.FluentPrayer
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:3:1.
MODELING: Gamliel and Yehoshua contrasted with Akiva’s conditional choice. Full and abbreviated forms treated as exclusive recommendations for a given occasion. -/

def conditional (p : Person) (fluent : Prop) (full : Prop) := p=Person.akiva ∧ (full ↔ fluent)

def complete (p : Person) (full : Prop) := p=«rabban-gamliel» ∧ full

def shorter (p : Person) (full : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ¬full

theorem recoverFluency (fluent : Prop) (full : Prop) : conditional Person.akiva fluent full → (complete «rabban-gamliel» full ↔ fluent) := by
  unfold conditional complete at *
  grind

theorem splitByFluency (fluent : Prop) (full : Prop) : conditional Person.akiva fluent full → (complete «rabban-gamliel» full ↔ ¬shorter «rabbi-yehoshua-b-hananyah» full) ∧ ¬conditional Person.akiva (¬fluent) full := by
  unfold conditional complete shorter at *
  grind

end Talmud.FluentPrayer
