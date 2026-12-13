import VerifiedTalmud.Catalog
/-! 4:4:2. DISTINCTION Yonah assigns the two patterns to different stages. Use separate groups of three at each stage. -/
namespace Talmud.ThinningStages
open Catalog

def remove (via : Person) (repeatPass : Bool) := if via = «rabbi-yonah» ∧ repeatPass then 1 else 2
def keep (via : Person) (r : Bool) := 3 - remove via r

theorem exchange (b : Bool) : remove «rabbi-yonah» b = keep «rabbi-yonah» (!b) := by cases b <;> decide

theorem stage (b : Bool) : remove «rabbi-yonah» b < keep «rabbi-yonah» b ↔ b = true := by cases b <;> decide

end Talmud.ThinningStages
