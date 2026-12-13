import VerifiedTalmud.Catalog

namespace Talmud.ConversionFund
open Catalog
set_option autoImplicit false

/-! Present conversion, a reserve for a future offering, and
the alternative placement of the ruling are three questions. -/
inductive Topic where | reserve | labor
inductive Version where | first | other
def explicitChain (v : Version) (t : Topic) : Option Person :=
  match v,t with
  | .first,.reserve => some «rav-ide-b-gershom»
  | _,_ => none

def endorsement (v : Version) (t : Topic) : Option Person :=
  match v,t with
  | .first,.reserve | .other,.labor => some «shimon-bar-yochai»
  | _,_ => none

theorem reserve_report (v : Version) :
    endorsement v .reserve = some «shimon-bar-yochai» ↔
    explicitChain v .reserve = some «rav-ide-b-gershom» := by
  cases v <;> simp [endorsement,explicitChain]

theorem destination (v : Version) :
    endorsement v .reserve = some «shimon-bar-yochai» ↔
    endorsement v .labor ≠ some «shimon-bar-yochai» := by
  cases v <;> simp [endorsement]

theorem no_common_topic :
    ¬∃ t, ∀ v, endorsement v t = some «shimon-bar-yochai» := by
  rintro ⟨t,h⟩
  have x := h .first
  have y := h .other
  cases t <;> simp [endorsement] at x y

inductive Policy where | original | rescinded
def decision : Policy → Option Person
  | .original => none
  | .rescinded => some «rabban-yochanan-b-zakkai»

/-- One quarter-dinar per person in the original ordinance. -/
def reserve (p : Policy) (n : Nat) :=
  match p with
  | .original => n
  | .rescinded => 0

theorem identify (n : Nat) (h : 0 < n) (p : Policy) :
    reserve p n = 0 ↔ decision p = some «rabban-yochanan-b-zakkai» := by
  cases p <;> simp [reserve,decision,Nat.ne_of_gt h]

theorem capacity (p : Policy) (n coins : Nat) :
    reserve p n ≤ 4*coins ↔
    decision p = some «rabban-yochanan-b-zakkai» ∨ n ≤ 4*coins := by
  cases p <;> simp [reserve,decision]

theorem no_funds_required (n : Nat) :
    reserve .rescinded n = 0 ∧ (reserve .original n = 0 ↔ n = 0) := by
  simp [reserve]

end Talmud.ConversionFund
