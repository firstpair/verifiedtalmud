import VerifiedTalmud.Catalog

namespace Talmud.HiveAnalogy
open Catalog

/- SOURCE: Bava Batra 66a:2–5.
MODELING: Eliezer's honey analogy uses a special scriptural basis. Compare inferring liability from attachment alone with allowing this independent basis. -/

def hiveAnalogy (p : Person) (attached : Prop) (verse : Prop) (liable : Prop) := p=Person.eliezer ∧ (liable ↔ attached ∨ verse)

theorem criterion (verse : Prop) : hiveAnalogy Person.eliezer False verse True ↔ verse := by
  unfold hiveAnalogy at *
  grind

theorem consequence (verse : Prop) : hiveAnalogy Person.eliezer False verse True ∧ hiveAnalogy Person.eliezer True verse True ↔ verse := by
  unfold hiveAnalogy at *
  grind

end Talmud.HiveAnalogy
