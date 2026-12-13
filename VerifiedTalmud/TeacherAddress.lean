import VerifiedTalmud.Catalog

namespace Talmud.TeacherAddress
open Catalog

/- SOURCE: Sanhedrin 100a:5.
MODELING: Use the English qualification about omission of title in interpreting Nahman’s bare-name example. Test against all name use without such qualification. -/

def caseRule (p : Person) (teacher : Prop) (named : Prop) (honorific : Prop) := p=«rav-nachman-b-yaakov» ∧ teacher ∧ named ∧ ¬honorific

theorem widerReading (teacher : Prop) (named : Prop) (honorific : Prop) : teacher ∧ named ∧ ¬caseRule «rav-nachman-b-yaakov» teacher named honorific ↔ teacher ∧ named ∧ honorific := by
  unfold caseRule at *
  grind

theorem roleLimitation (teacher : Prop) (named : Prop) (honorific : Prop) : named → ¬honorific → (caseRule «rav-nachman-b-yaakov» teacher named honorific ↔ teacher) := by
  unfold caseRule at *
  grind

end Talmud.TeacherAddress
