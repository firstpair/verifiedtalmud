import VerifiedTalmud.Catalog

namespace Talmud.RecognitionAndPresumption
open Catalog

/- SOURCE: Bava Batra 127b:4–7.
MODELING: Restrict to paternal identification of the firstborn. Contrary means an existing presumption would be displaced. No determination of other status claims. -/

def judge (p : Person) (identifies : Prop) := p=«rabbi-yehudah-b-ilai» ∧ identifies

def sages (identifies : Prop) (contrary : Prop) := identifies ∧ ¬contrary

theorem whenIdentificationSuffices (identifies : Prop) (contrary : Prop) : ¬(judge «rabbi-yehudah-b-ilai» identifies ↔ sages identifies contrary) ↔ identifies ∧ contrary := by
  unfold judge sages at *
  grind

theorem effectOfResolvingUncertainty (contrary : Prop) : (¬(judge «rabbi-yehudah-b-ilai» True ↔ judge «rabbi-yehudah-b-ilai» False)) ∧ (¬(sages True contrary ↔ sages False contrary) ↔ ¬contrary) := by
  unfold judge sages at *
  grind

end Talmud.RecognitionAndPresumption
