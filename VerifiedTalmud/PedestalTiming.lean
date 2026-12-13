import VerifiedTalmud.Catalog

namespace Talmud.PedestalTiming
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:4:8.
MODELING: Rav’s immediate prohibition and later cancellation are different temporal claims. Test the apparent clash only with a persistence premise. -/

def initial (p : Person) (immediate : Prop) := p=rav ∧ immediate

def effect (annulled : Prop) (later : Prop) := annulled → ¬later

theorem temporalGap (immediate : Prop) (annulled : Prop) (later : Prop) : initial rav immediate → effect annulled later → annulled → ¬(immediate → later) := by
  unfold initial effect at *
  grind

theorem noReversal (immediate : Prop) (annulled : Prop) : initial rav immediate → ¬annulled → effect annulled True ∧ effect annulled False := by
  unfold initial effect at *
  grind

end Talmud.PedestalTiming
