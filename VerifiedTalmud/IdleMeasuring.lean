import VerifiedTalmud.Catalog

namespace Talmud.IdleMeasuring
open Catalog

/- SOURCE: Shabbat 157b:2.
MODELING: Ulla questions deliberate measurement outside a commandment. The response distinguishes idle activity. Test exposure to that question only. -/

def idleMeasuring (p : Person) (intent : Prop) (mitzvah : Prop) := p=«ulla» ∧ (intent ∧ ¬mitzvah)

theorem criterion (intent : Prop) (mitzvah : Prop) : ¬idleMeasuring «ulla» intent mitzvah ↔ ¬intent ∨ mitzvah := by
  unfold idleMeasuring at *
  grind

theorem consequence (intent : Prop) (mitzvah : Prop) : idleMeasuring «ulla» intent mitzvah ∧ ¬idleMeasuring «ulla» intent True ↔ intent ∧ ¬mitzvah := by
  unfold idleMeasuring at *
  grind

end Talmud.IdleMeasuring
