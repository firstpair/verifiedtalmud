import VerifiedTalmud.Catalog

namespace Talmud.DepositSale
open Catalog
set_option autoImplicit false

/- none records an unnamed depositor. It does not identify a person. -/
def consulted (depositor : Option Person) (keeper judge : Person) :=
  (depositor = some «rebbi-johanan-from-haqoq» ∧ keeper = «rabbi-chiyya» ∧ judge = «rabi») ∨
  (depositor = none ∧ keeper = «rav-chiya-b-ashi» ∧ judge = «rav»)

def reported (owner : Option Person) (keeper judge : Person) (now limit : Nat) (court : Prop) :=
  consulted owner keeper judge ∧ now = limit ∧ court

theorem same_conditions (n d : Nat) (court : Prop) :
    reported (some «rebbi-johanan-from-haqoq») «rabbi-chiyya» «rabi» n d court ↔
    reported none «rav-chiya-b-ashi» «rav» n d court := by
  simp [reported,consulted]

theorem distinct_records (k a b : Person) (x y : Option Person) (n d : Nat) (c : Prop)
    (ha : reported x k a n d c) (hb : reported y k b n d c) : x = y ∧ a = b := by
  have h : «rabbi-chiyya» ≠ «rav-chiya-b-ashi» := by decide
  unfold reported consulted at ha hb
  grind

theorem no_early_sale (k j : Person) (n d : Nat) (h : n < d) :
    ¬reported (some «rebbi-johanan-from-haqoq») k j n d True :=
  fun r => Nat.ne_of_lt h r.2.1

end Talmud.DepositSale
