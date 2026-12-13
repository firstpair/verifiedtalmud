import VerifiedTalmud.Catalog

namespace Talmud.PurchasedField
open Catalog

/- SOURCE: Arakhin 14a:5–6.
MODELING: Consider only purchased fields of integral kor area at the stated full rate. Compare Eliezer’s base assessment with market price, excluding the separate ancestral supplement. -/

def due (p : Option Person) (area price : Nat) :=
  if p=some Person.eliezer then 50*area else price

theorem pool (a b v w : Nat) (h : due (some Person.eliezer) (a+b) (v+w) = due none (a+b) (v+w)) : v-50*a = 50*b-w := by
  simp [due] at *; omega

theorem raisePrice (a v : Nat) : (∃ n, due none a (v+n) = due (some Person.eliezer) a v) ↔ v≤50*a := by
  simp [due]
  constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨50*a-v, by omega⟩

end Talmud.PurchasedField
