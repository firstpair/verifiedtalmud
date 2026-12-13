import VerifiedTalmud.Catalog

namespace Talmud.SparseOrUneven
open Catalog

/- SOURCE: Sukkah 22a:1–3.
MODELING: Track only the textual cases explicitly licensed in the first clause, not a full ruling on all roofs. Contrast Rav's single construction with Shmuel's two cases. -/

def single (p : Person) (shade : Nat) (sun : Nat) (sparse : Prop) := p=rav ∧ sparse ∧ sun<shade

def two (p : Person) (shade : Nat) (sun : Nat) (uneven : Prop) := p=«shmuel-(amora)» ∧ (uneven ∨ sun<shade)

theorem onewayContainment (shade : Nat) (sun : Nat) (sparse : Prop) (uneven : Prop) : single rav shade sun sparse → two «shmuel-(amora)» shade sun uneven := by
  unfold single two at *
  grind

theorem additionalCases (shade : Nat) (sun : Nat) (sparse : Prop) (uneven : Prop) : two «shmuel-(amora)» shade sun uneven ∧ ¬single rav shade sun sparse ↔ (uneven ∧ shade≤sun) ∨ (sun<shade ∧ ¬sparse) := by
  unfold single two at *
  grind

end Talmud.SparseOrUneven
