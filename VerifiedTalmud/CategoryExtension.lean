import VerifiedTalmud.Catalog

namespace Talmud.CategoryExtension
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 4:5:3.
MODELING: Use Zeira’s tentative reconstruction for the ordinary ox. Distinguish ordinary damages from the separate fixed payment. -/

def reconstruction (p : Person) (damages : Prop) (special : Prop) := p=«rav-zera» ∧ damages ∧ ¬special

def proposal (damages : Prop) (special : Prop) (extend : Prop) := extend → (damages → special)

theorem analogyLimit (damages : Prop) (special : Prop) (extend : Prop) : reconstruction «rav-zera» damages special → proposal damages special extend → ¬extend := by
  unfold reconstruction proposal at *
  grind

theorem whatDefeatsGeneralization (damages : Prop) (special : Prop) : ¬(damages → special) ↔ reconstruction «rav-zera» damages special := by
  unfold reconstruction at *
  grind

end Talmud.CategoryExtension
