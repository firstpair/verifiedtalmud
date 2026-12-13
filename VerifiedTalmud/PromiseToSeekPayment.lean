import VerifiedTalmud.Catalog

namespace Talmud.PromiseToSeekPayment
open Catalog

/- SOURCE: Bava Metzia 67b:11.
MODELING: Separate the direct promise from the promise to try. Test Ravina against the concluding ruling only in the two reported cases. -/

def ravinaTest (promises : Prop) (effort : Prop) (stops : Prop) := ¬(promises ↔ effort) ∧ (stops ↔ promises)

def finalRule (promises : Prop) (effort : Prop) (stops : Prop) := ¬(promises ↔ effort) ∧ stops

theorem practicalAgreement (promises : Prop) (effort : Prop) (stops : Prop) : ravinaTest promises effort stops ∧ finalRule promises effort stops ↔ promises ∧ ¬effort ∧ stops := by
  unfold ravinaTest finalRule at *
  grind

theorem weakerUndertaking (promises : Prop) (effort : Prop) (stops : Prop) : effort → ¬promises → (ravinaTest promises effort stops ↔ ¬finalRule promises effort stops) := by
  unfold ravinaTest finalRule at *
  grind

end Talmud.PromiseToSeekPayment
