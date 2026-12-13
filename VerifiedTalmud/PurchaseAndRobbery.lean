import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 103b:8. Shimon ben Elazar limits the Tarfon–Akiva dispute to robbery and excludes purchase.
MODEL: Model the principal only in this baraita with five possible owners, without extrapolating to the subsequent oath discussion.
-/
namespace Talmud.PurchaseAndRobbery
open Catalog

def outlay (v : Person) (purchase : Bool) (amount : Nat) :=
  if v=«rabbi-akiva» ∧ purchase=false then 5*amount else amount

theorem gap (p : Bool) (n : Nat) :
    outlay «rabbi-akiva» p n ≠ outlay «rabbi-tarfon» p n ↔ p=false ∧ 0<n := by
  cases p <;> simp [outlay,«rabbi-akiva»,«rabbi-tarfon»] <;> omega

theorem portfolio (p r : Nat) :
    outlay «rabbi-akiva» true p + outlay «rabbi-akiva» false r = outlay «rabbi-tarfon» true p + outlay «rabbi-tarfon» false r + 4*r := by
  simp [outlay,«rabbi-akiva»,«rabbi-tarfon»]; omega

end Talmud.PurchaseAndRobbery
