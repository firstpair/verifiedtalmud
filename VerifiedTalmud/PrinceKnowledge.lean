import VerifiedTalmud.Catalog

namespace Talmud.PrinceKnowledge
open Catalog

/- SOURCE: Keritot 26a:30–31.
MODELING: Abaye’s rebuttal targets transfer from fixed cases. Surplus denotes textual redundancy on this particular derivation only. -/

def limit (p : Person) (transferable : Prop) (stable : Prop) := p=abaye ∧ (transferable → stable)

def reuse (transferable : Prop) (surplus : Prop) := surplus → transferable

theorem blockedReassignment (transferable : Prop) (stable : Prop) (surplus : Prop) : limit abaye transferable stable → reuse transferable surplus → ¬stable → ¬surplus := by
  unfold limit reuse at *
  grind

theorem costOfReassignment (transferable : Prop) (stable : Prop) (surplus : Prop) : limit abaye transferable stable → reuse transferable surplus → surplus → stable ∧ transferable := by
  unfold limit reuse at *
  grind

end Talmud.PrinceKnowledge
