import VerifiedTalmud.Catalog

namespace Talmud.ManagingBrother
open Catalog

/- SOURCE: Bava Batra 52a:8–9.
MODELING: Represent Rav's view as qualified by Samuel's contested concession for heirs. Brothers means that the other brothers must supply proof. -/

def original (p : Person) (deceased : Prop) (brothers : Prop) := p=rav ∧ (brothers ↔ deceased)

def samuel (p : Person) (brothers : Prop) := p=«shmuel-(amora)» ∧ brothers

theorem disputedBurden (deceased : Prop) (brothers : Prop) : ¬(original rav deceased brothers ↔ samuel «shmuel-(amora)» brothers) ↔ ¬deceased := by
  unfold original samuel at *
  grind

theorem consequenceOfRejectingTheConcession (deceased : Prop) (brothers : Prop) : original rav deceased brothers → deceased → samuel «shmuel-(amora)» brothers ∧ ¬original rav False brothers := by
  unfold original samuel at *
  grind

end Talmud.ManagingBrother
