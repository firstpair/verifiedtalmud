import VerifiedTalmud.Catalog

namespace Talmud.ReplyOrder
open Catalog

/- SOURCE: Bava Kamma 41b:14–16.
MODELING: Rava’s two reported orders for Eliezer’s replies to Akiva. Tavyomi places the evidentiary answer first. Compare strict positions in a sequence, leaving the rival attribution unresolved. -/

def order (p : Person) (evidence : Nat) (intent : Nat) := p=«rebbi-tavyome» ∧ (evidence<intent)

theorem criterion (evidence : Nat) (intent : Nat) (h : evidence≠intent) : order «rebbi-tavyome» evidence intent ↔ ¬order «rebbi-tavyome» intent evidence := by
  unfold order at *
  grind

theorem consequence (evidence : Nat) (intent : Nat) (n : Nat) : order «rebbi-tavyome» (n+evidence) (n+intent) ↔ order «rebbi-tavyome» evidence intent := by
  unfold order at *
  grind

end Talmud.ReplyOrder
