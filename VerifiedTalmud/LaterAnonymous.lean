import VerifiedTalmud.Catalog

namespace Talmud.LaterAnonymous
open Catalog

/- SOURCE: Yevamot 42b:10.
MODELING: Abbahu answers the attendant’s questions about two entries in the Mishnah. Compare their order, without resolving conflicts between different collections. -/

def laterAnonymous (p : Person) (dispute : Nat) (anonymousAt : Nat) := p=«rabbi-abahu» ∧ (dispute<anonymousAt)

theorem criterion (dispute : Nat) (anonymousAt : Nat) (h : anonymousAt≤dispute) (d : Nat) : laterAnonymous «rabbi-abahu» dispute (anonymousAt+d) ↔ dispute-anonymousAt<d := by
  unfold laterAnonymous at *
  grind

theorem consequence (dispute : Nat) (anonymousAt : Nat) (h : dispute≠anonymousAt) : laterAnonymous «rabbi-abahu» anonymousAt dispute ↔ ¬laterAnonymous «rabbi-abahu» dispute anonymousAt := by
  unfold laterAnonymous at *
  grind

end Talmud.LaterAnonymous
