import VerifiedTalmud.Catalog

namespace Talmud.CourtyardAdornments
open Catalog

/- SOURCE: Shabbat 64b:12–13.
MODELING: Hold all other issues aside. Rav transfers public restrictions subject to two exceptions. Compare the reported treatment of all ornaments like the cap. -/

def transfer (p : Person) (forbidden : Prop) (cap : Prop) (wig : Prop) := p=rav ∧ forbidden ∧ ¬cap ∧ ¬wig

theorem unrestrictedResult (forbidden : Prop) (cap : Prop) (wig : Prop) : ¬transfer rav forbidden cap wig ↔ ¬forbidden ∨ cap ∨ wig := by
  unfold transfer at *
  grind

theorem independentException (forbidden : Prop) (cap : Prop) (wig : Prop) : forbidden ∧ ¬cap ∧ ¬transfer rav forbidden cap wig ↔ forbidden ∧ ¬cap ∧ wig := by
  unfold transfer at *
  grind

end Talmud.CourtyardAdornments
