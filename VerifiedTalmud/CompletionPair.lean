import VerifiedTalmud.Catalog

namespace Talmud.CompletionPair
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 6:1:12.
MODELING: Generalize the three successive contributing pairs to a positive sequence numbered from one. Contrast Zeira's contribution test with Hila's completion test. -/

def contributes (p : Person) (ordinal : Nat) (total : Nat) := p=«rav-zera» ∧ 1≤ordinal ∧ ordinal≤total

def finishes (p : Person) (ordinal : Nat) (total : Nat) := p=«rabbi-ila-jerusalem» ∧ 1≤ordinal ∧ ordinal=total

theorem additionalCompanions (ordinal : Nat) (total : Nat) : contributes «rav-zera» ordinal total ∧ ¬finishes «rabbi-ila-jerusalem» ordinal total ↔ 1≤ordinal ∧ ordinal<total := by
  unfold contributes finishes at *
  grind

theorem appendingAStage (ordinal : Nat) (total : Nat) : finishes «rabbi-ila-jerusalem» ordinal total → contributes «rav-zera» ordinal (total+1) ∧ ¬finishes «rabbi-ila-jerusalem» ordinal (total+1) := by
  unfold contributes finishes at *
  grind

end Talmud.CompletionPair
