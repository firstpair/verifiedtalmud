import VerifiedTalmud.Catalog

namespace Talmud.MilkPurpose
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:2:1–5.
MODELING: Judah distinguishes drying from collecting milk. Compare his exception with the categorical prohibition attributed to Judah ben Beteira, without selecting between that name’s catalog entries. -/

def milkPurpose (p : Person) (tied : Prop) (drying : Prop) (milk : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (tied ∧ drying ∧ ¬milk)

theorem criterion (tied : Prop) (drying : Prop) (milk : Prop) (h : drying ↔ ¬milk) : milkPurpose «rabbi-yehudah-b-ilai» tied drying milk ↔ tied ∧ drying := by
  unfold milkPurpose at *
  grind

theorem consequence (tied : Prop) : milkPurpose «rabbi-yehudah-b-ilai» tied True False ∧ ¬milkPurpose «rabbi-yehudah-b-ilai» tied False True ↔ tied := by
  unfold milkPurpose at *
  grind

end Talmud.MilkPurpose
