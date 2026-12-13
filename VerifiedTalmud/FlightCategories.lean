import VerifiedTalmud.Catalog

namespace Talmud.FlightCategories
open Catalog

/- SOURCE: Bava Metzia 39a:8.
MODELING: Compare Shmuel’s express captive case with Nahman’s extension. Among fugitives take only the two reasons discussed, tax and the contrasting serious accusation. -/

def explicitCase (p : Person) (captive : Prop) := p=«shmuel-(amora)» ∧ captive

def extensionCase (p : Person) (captive : Prop) (flight : Prop) (tax : Prop) := p=«rav-nachman-b-yaakov» ∧ (captive ∨ (flight ∧ ¬tax))

theorem addedClass (captive : Prop) (flight : Prop) (tax : Prop) : extensionCase «rav-nachman-b-yaakov» captive flight tax ∧ ¬explicitCase «shmuel-(amora)» captive ↔ ¬captive ∧ flight ∧ ¬tax := by
  unfold explicitCase extensionCase at *
  grind

theorem reasonInferred (captive : Prop) (flight : Prop) (tax : Prop) : flight → (¬extensionCase «rav-nachman-b-yaakov» captive flight tax ↔ tax ∧ ¬captive) := by
  unfold extensionCase at *
  grind

end Talmud.FlightCategories
