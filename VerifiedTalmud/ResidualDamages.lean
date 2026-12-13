import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 1:1:10.
MODEL: Formalize Rebbi Nasa's two counterfactuals. Values are nonnegative
integers. Direct and enabling damage are compared on the same valuation.
Use the two conclusions in the passage, not the contested verse parsing.
-/

namespace Talmud.ResidualDamages
open Catalog

/-- Direct and enabling amounts under each cited requirement. -/
def supports (authority : Person) (whole left direct enabled : Nat) : Prop :=
  (authority = «rabbi-chanina-b-chama» ∧ direct = whole-left) ∨
  (authority = «bar-pedaiah» ∧ enabled = whole-left)

def combined (reader a b : Person) (w l d e : Nat) : Prop :=
  reader = «rebbi-nasa» ∧ supports a w l d e ∧ supports b w l d e

theorem restoration (w l d e : Nat) (hl : l ≤ w) :
    combined «rebbi-nasa» «rabbi-chanina-b-chama» «bar-pedaiah» w l d e ↔
    d + l = w ∧ e + l = w := by
  simp [combined,supports,«bar-pedaiah»,«rabbi-chanina-b-chama»]
  omega

theorem firstAlone (w l : Nat) :
    (supports «rabbi-chanina-b-chama» w l (w-l) 0 ∧
      ¬ supports «bar-pedaiah» w l (w-l) 0) ↔ l < w := by
  simp [supports,«bar-pedaiah»,«rabbi-chanina-b-chama»]
  omega

theorem secondAlone (w l : Nat) (hl : l ≤ w) :
    (supports «bar-pedaiah» w l w (w-l) ∧
      ¬ supports «rabbi-chanina-b-chama» w l w (w-l)) ↔ 0 < l := by
  simp [supports,«bar-pedaiah»,«rabbi-chanina-b-chama»]
  omega

theorem bothNeeded (w l : Nat) (hl : l ≤ w) :
    (¬ combined «rebbi-nasa» «rabbi-chanina-b-chama» «bar-pedaiah» w l (w-l) 0 ∧
      ¬ combined «rebbi-nasa» «rabbi-chanina-b-chama» «bar-pedaiah» w l w (w-l)) ↔
    0 < l ∧ l < w := by
  rw [restoration _ _ _ _ hl,restoration _ _ _ _ hl]
  omega

theorem aggregateError (w l d e : Nat) (hl : l ≤ w)
    (h : combined «rebbi-nasa» «rabbi-chanina-b-chama» «bar-pedaiah» w l d e) :
    (w-d) + (e-0) = w ∧ (w-d = e ↔ 2*l = w) := by
  have := (restoration w l d e hl).mp h
  omega

theorem twoValuations (w l x d e u v : Nat) (hl : l ≤ x) (hx : x ≤ w)
    (h : combined «rebbi-nasa» «rabbi-chanina-b-chama» «bar-pedaiah» w l d e)
    (k : combined «rebbi-nasa» «rabbi-chanina-b-chama» «bar-pedaiah» w x u v) :
    d-u = x-l ∧ e-v = x-l := by
  have := (restoration w l d e (Nat.le_trans hl hx)).mp h
  have := (restoration w x u v hx).mp k
  omega

end Talmud.ResidualDamages
