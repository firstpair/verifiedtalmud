import VerifiedTalmud.Catalog

namespace Talmud.DeliveryClaim
open Catalog

/- SOURCE: Gittin 14b:13–15.
MODELING: Model the proposed reading through Rabbi in Meir’s name. Assume the recipient remains alive. Distinguish acquisition on instruction from fulfillment after death. -/

def result (r p : Person) (died acquired fulfill : Prop) := r=rabi ∧ p=«rabbi-meir» ∧ ¬acquired ∧ (died ↔ fulfill)

theorem pair (a b c d : Prop) (h : result rabi «rabbi-meir» False a b) (k : result rabi «rabbi-meir» True c d) : (a ↔ c) ∧ ¬b ∧ d := by
  unfold result at *
  grind

theorem failCase : ¬∃ g : Prop → Prop, ∀ d, result rabi «rabbi-meir» d False (g False) := by
  rintro ⟨g,h⟩
  have a:=h True
  have b:=h False
  unfold result at a b; grind

end Talmud.DeliveryClaim
