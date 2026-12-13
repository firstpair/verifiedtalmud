import VerifiedTalmud.Catalog

namespace Talmud.AdmonSecurity
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:8:1–2.
MODELING: Model the arithmetic behind the objection to Admon. The field price can offset the debt at sale. Do not infer the actual existence of debt or intentions. -/

def left (p : Person) (debt price : Nat) := if p=«admon» then debt-price else debt

theorem allPaid (d v : Nat) : left «admon» d v=0 ↔ d≤v := by
  simp [left] <;> omega

theorem two (d a b : Nat) : left «admon» (left «admon» d a) b=left «admon» d (a+b) := by
  simp [left]; omega

end Talmud.AdmonSecurity
