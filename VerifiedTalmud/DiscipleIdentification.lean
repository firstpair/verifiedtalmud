import VerifiedTalmud.Catalog

namespace Talmud.DiscipleIdentification
open Catalog

/- SOURCE: Eruvin 13a:7.
MODELING: Yehoshua ben Levi’s identifying formula concerns an unnamed disciple citing Ishmael before Akiva. No uniqueness of dual discipleship assumed. -/

def identifies (p : Person) (ishmael : Prop) (beforeAkiva : Prop) (anonymous : Prop) (meir : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (ishmael ∧ beforeAkiva ∧ anonymous → meir)

theorem missingAttribution (ishmael : Prop) (beforeAkiva : Prop) (anonymous : Prop) (meir : Prop) : identifies «rabbi-yehoshua-b-levi» ishmael beforeAkiva anonymous meir → beforeAkiva → anonymous → ¬meir → ¬ishmael := by
  unfold identifies at *
  grind

theorem settingEssential (ishmael : Prop) (beforeAkiva : Prop) (anonymous : Prop) : ishmael → anonymous → ¬beforeAkiva → identifies «rabbi-yehoshua-b-levi» ishmael beforeAkiva anonymous False ∧ ¬(ishmael ∧ anonymous → False) := by
  unfold identifies at *
  grind

end Talmud.DiscipleIdentification
