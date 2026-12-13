import VerifiedTalmud.Catalog

namespace Talmud.DyedThreads
open Catalog

/- SOURCE: Eruvin 96b:13–15.
MODELING: Rava locates the dispute in whether preparation effort rules out an alternative purpose. Model reliance on the cut-thread inference only. -/

def dyedThreads (p : Person) (cut : Prop) (effort : Prop) (alternative : Prop) := p=rava ∧ (cut ∧ effort ∧ ¬alternative)

theorem criterion (cut : Prop) (alternative : Prop) : dyedThreads rava cut True alternative ∧ ¬dyedThreads rava cut False alternative ↔ cut ∧ ¬alternative := by
  unfold dyedThreads at *
  grind

theorem consequence (cut : Prop) (effort : Prop) (alternative : Prop) (h : cut ∧ effort) : ¬dyedThreads rava cut effort alternative ↔ alternative := by
  unfold dyedThreads at *
  grind

end Talmud.DyedThreads
