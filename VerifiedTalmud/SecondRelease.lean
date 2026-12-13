import VerifiedTalmud.Catalog

namespace Talmud.SecondRelease
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 8:9:1–2.
MODELING: Yose bar Bun’s explanation of the schools’ disagreement after the inn stay. Require prior full marriage and a ground not producing the aversion posited in the argument. -/

def again (p : Person) (married : Prop) (aversion : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (married ∧ ¬aversion)

theorem criterion (married : Prop) : again «rebbi-yose-b-rebbu-abun» married False ∧ ¬again «rebbi-yose-b-rebbu-abun» married True ↔ married := by
  unfold again at *
  grind

theorem consequence (married : Prop) (aversion : Prop) (h : ¬aversion) : ¬again «rebbi-yose-b-rebbu-abun» married aversion ↔ ¬married := by
  unfold again at *
  grind

end Talmud.SecondRelease
