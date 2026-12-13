import VerifiedTalmud.Catalog

namespace Talmud.LivingPartitionReversal
open Catalog

/- SOURCE: Eruvin 44a:8–10.
MODELING: Analyze the provisional pairing of rulings between sukkah and Sabbath. Counts means a genuine partition. This does not claim the proposed explanation survives later objections. -/

def meir (p : Person) (counts : Prop) := p=«rabbi-meir» ∧ ¬counts

def yehuda (p : Person) (counts : Prop) := p=«rabbi-yehudah-b-ilai» ∧ counts

def link (counts : Prop) (maySet : Prop) := maySet ↔ ¬counts

theorem oppositeLegalConsequence (counts : Prop) (maySet : Prop) : link counts maySet → (maySet ↔ meir «rabbi-meir» counts ∧ ¬yehuda «rabbi-yehudah-b-ilai» counts) := by
  unfold meir yehuda link at *
  grind

theorem noSharedOutcome (counts : Prop) (maySet : Prop) : link counts maySet → (meir «rabbi-meir» counts → ¬link True maySet) ∧ (yehuda «rabbi-yehudah-b-ilai» counts → ¬link False maySet) := by
  unfold meir yehuda link at *
  grind

end Talmud.LivingPartitionReversal
