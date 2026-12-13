import VerifiedTalmud.Catalog

namespace Talmud.LoanedUtensils
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 4:1:1–3.
MODELING: Lakish reads a vow about food benefit. Restrict to otherwise loanable tools and distinguish food preparation from saving a rental fee. Leave loans of cash unresolved. -/

def barred (p : Person) (food : Prop) (fee : Prop) := p=«rabbi-shimon-b-lakish» ∧ (food ∨ fee)

theorem criterion (food : Prop) (fee : Prop) : barred «rabbi-shimon-b-lakish» food True ∧ ¬barred «rabbi-shimon-b-lakish» food fee ↔ ¬food ∧ ¬fee := by
  unfold barred at *
  grind

theorem consequence (food : Prop) (fee : Prop) : ¬barred «rabbi-shimon-b-lakish» food fee ↔ ¬food ∧ ¬fee := by
  unfold barred at *
  grind

end Talmud.LoanedUtensils
