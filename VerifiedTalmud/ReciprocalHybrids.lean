import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalHybrids
open Catalog

/- SOURCE: Chullin 79a:3–4.
MODELING: Restrict to horse and donkey crosses and compare Shmuel's report of Yehuda's maternal test to the single-class reading. Do not decide the later uncertainty over paternity. -/

def maternal (p : Person) (firstHorseMother : Prop) (secondHorseMother : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (firstHorseMother ↔ secondHorseMother)

def oneClass (p : Person) (bothHybrids : Prop) := p=«shmuel-(amora)» ∧ bothHybrids

theorem reverseParentage (firstHorseMother : Prop) (secondHorseMother : Prop) (bothHybrids : Prop) : oneClass «shmuel-(amora)» bothHybrids ∧ ¬maternal «rabbi-yehudah-b-ilai» firstHorseMother secondHorseMother ↔ bothHybrids ∧ (firstHorseMother ↔ ¬secondHorseMother) := by
  unfold maternal oneClass at *
  grind

theorem threeHybrids (firstHorseMother : Prop) (secondHorseMother : Prop) : ∀ middle, ¬maternal «rabbi-yehudah-b-ilai» firstHorseMother middle → ¬maternal «rabbi-yehudah-b-ilai» middle secondHorseMother → maternal «rabbi-yehudah-b-ilai» firstHorseMother secondHorseMother := by
  unfold maternal at *
  grind

end Talmud.ReciprocalHybrids
