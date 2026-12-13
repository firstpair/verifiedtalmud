import VerifiedTalmud.Catalog

namespace Talmud.ExistingDaughters
open Catalog

/- SOURCE: Ketubot 102b:11–15.
MODELING: The initial acquisition explanation uses presence, the revision uses prior coverage by a court stipulation. Test only the extra effect under discussion. -/

def presence (present : Prop) (effective : Prop) := effective ↔ present

def coverage (covered : Prop) (effective : Prop) := effective ↔ ¬covered

theorem remarriageObjection (present : Prop) (covered : Prop) (effective : Prop) : present → covered → (presence present effective ↔ ¬coverage covered effective) := by
  unfold presence coverage at *
  grind

theorem whatTheOriginalExampleMasks (present : Prop) (covered : Prop) (effective : Prop) : coverage covered effective → (presence present effective ↔ ¬(present ↔ covered)) := by
  unfold presence coverage at *
  grind

end Talmud.ExistingDaughters
