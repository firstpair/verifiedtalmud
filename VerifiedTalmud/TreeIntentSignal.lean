import VerifiedTalmud.Catalog

namespace Talmud.TreeIntentSignal
open Catalog

/- SOURCE: Avodah Zarah 48a:11–12.
MODELING: Compare Yose son of Yehuda's default with the alternative explanation by the sages. In this setup alteration signals interest in the addition rather than the original tree. -/

def yose (p : Person) (altered : Prop) (baseForbidden : Prop) := p=«rabbi-yose-b-yehudah» ∧ (baseForbidden ↔ ¬altered)

def sages (baseForbidden : Prop) := ¬baseForbidden

theorem whyAttributionStaysOpen (altered : Prop) (baseForbidden : Prop) : yose «rabbi-yose-b-yehudah» altered baseForbidden → (sages baseForbidden ↔ altered) := by
  unfold yose sages at *
  grind

theorem discriminatingCase (altered : Prop) (baseForbidden : Prop) : ¬altered → (yose «rabbi-yose-b-yehudah» altered baseForbidden ↔ ¬sages baseForbidden) := by
  unfold yose sages at *
  grind

end Talmud.TreeIntentSignal
