import VerifiedTalmud.Catalog

namespace Talmud.ChildTrade
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:8:1–2.
MODELING: Yohanan invokes livelihood for young children’s purchases and sales of movables. Test the extent of the stated exception alone over collections of two transaction types. -/

def covered (p : Person) (looseBuys : Nat) (looseSales : Nat) (other : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<looseBuys+looseSales ∧ other=0)

theorem criterion (looseBuys : Nat) (looseSales : Nat) (other : Nat) (h : looseBuys+looseSales+other>0) : covered «rabbi-yochanan-b-napacha» looseBuys looseSales other ↔ other=0 := by
  unfold covered at *
  grind

theorem consequence (looseBuys : Nat) (looseSales : Nat) (other : Nat) : covered «rabbi-yochanan-b-napacha» looseBuys looseSales other ↔ covered «rabbi-yochanan-b-napacha» looseSales looseBuys other := by
  unfold covered at *
  grind

end Talmud.ChildTrade
