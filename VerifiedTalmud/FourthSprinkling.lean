import VerifiedTalmud.Catalog

namespace Talmud.FourthSprinkling
open Catalog

/- SOURCE: Yoma 8b:2–5.
MODELING: Use Sunday zero through Sabbath six. Deduct the fourth day of seclusion and Sabbath from seven potential days, counting a coincident exclusion once. This models Rava’s discretionary schedule. -/

def available (p : Person) (start count : Nat) :=
 p=rava ∧ start<7 ∧ count=7-(if (start+3)%7=6 then 1 else 2)

theorem six (s : Nat) : available rava s 6 ↔ s=3 := by
  simp [available]; split <;> omega

theorem five (s : Nat) : available rava s 5 ↔ s<7 ∧ s≠3 := by
  simp [available]; split <;> omega

end Talmud.FourthSprinkling
