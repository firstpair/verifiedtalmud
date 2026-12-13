import VerifiedTalmud.Catalog

namespace Talmud.TerumaContrast
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 14:7:2.
MODELING: The baraita contrasts the incomplete priestly marriage with a later levirate link. In the affected cases either original partner's change prevents access through the first marriage, and even a levir with the same limitation enables it. -/

def terumaContrast (him : Prop) (her : Prop) (levir : Prop) (access : Prop) := (him ∨ her) ∧ (access ↔ levir)

theorem criterion (him : Prop) (her : Prop) : terumaContrast him her True True ∧ terumaContrast him her False False ↔ him ∨ her := by
  unfold terumaContrast at *
  grind

theorem consequence : terumaContrast True False True True ∧ terumaContrast False True True True := by
  unfold terumaContrast at *
  grind

end Talmud.TerumaContrast
