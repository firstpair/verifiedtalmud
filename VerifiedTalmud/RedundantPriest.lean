import VerifiedTalmud.Catalog

namespace Talmud.RedundantPriest
open Catalog

/- SOURCE: Zevachim 65a:9.
MODELING: Track Rabbi Akiva's redundancy argument. Compare priestly status already given by access with the additional personal-performance condition. -/

def known (priest : Prop) (access : Prop) := access → priest

def extra (p : Person) (priest : Prop) (direct : Prop) (access : Prop) := p=Person.akiva ∧ (access → priest ∧ direct)

theorem strongerReading (priest : Prop) (direct : Prop) (access : Prop) : extra Person.akiva priest direct access → known priest access := by
  unfold known extra at *
  grind

theorem residualDemand (priest : Prop) (direct : Prop) (access : Prop) : known priest access → (¬extra Person.akiva priest direct access ↔ access ∧ ¬direct) := by
  unfold known extra at *
  grind

end Talmud.RedundantPriest
