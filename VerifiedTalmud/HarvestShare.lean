import VerifiedTalmud.Catalog

namespace Talmud.HarvestShare
open Catalog

/- SOURCE: Jerusalem Peah 5:4:1,3–4. Compare the field contracted
for a share with the promise of a third of what one cuts. Hebrew 5:4:3
names Hiyya bar Bun, while the English reverses the names. No
attribution to either reading is used. MODELING: The two contracts
must be otherwise eligible. Compare rights for this field only. -/

inductive Contract where | field | labor deriving DecidableEq
inductive Gift where | gleanings | forgotten | corner | poorTithe deriving DecidableEq

def available (p : Person) (c : Contract) (g : Gift) :=
  p = «rabbi-yehudah-b-ilai» ∧ c = .labor ∧ g ≠ .poorTithe

def leftBehind (p : Person) (g : Gift) :=
  p = «rebbi-abbahu-b-naggari» ∧ (g = .gleanings ∨ g = .forgotten ∨ g = .corner)

theorem exactClass (g : Gift) :
    available «rabbi-yehudah-b-ilai» .labor g ↔ leftBehind «rebbi-abbahu-b-naggari» g := by
  cases g <;> simp [available,leftBehind]

theorem change (g : Gift) :
    (¬ (available «rabbi-yehudah-b-ilai» .field g ↔
      available «rabbi-yehudah-b-ilai» .labor g)) ↔ leftBehind «rebbi-abbahu-b-naggari» g := by
  rw [← exactClass]
  simp [available]

theorem recoverContract (g : Gift) (h : leftBehind «rebbi-abbahu-b-naggari» g)
    (a b : Contract) :
    (available «rabbi-yehudah-b-ilai» a g ↔ available «rabbi-yehudah-b-ilai» b g) ↔ a = b := by
  have k := (exactClass g).mpr h
  cases a <;> cases b <;> simp [available,k.2.2]

-- Even identical fractional and absolute compensation can arise from
-- either agreement when the worker harvests the entire field.
theorem amountNotEnough (n : Nat) :
    ¬ ∃ rule : Nat → Nat → Prop, ∀ c : Contract,
      (rule (3*n) n ↔ available «rabbi-yehudah-b-ilai» c .corner) := by
  rintro ⟨f,h⟩
  have yes := (h .labor).mpr ⟨rfl,rfl,by decide⟩
  have no := ((h .field).mp yes).2.1
  cases no

theorem firstDifference (a b : Contract) :
    (∀ g, available «rabbi-yehudah-b-ilai» a g → available «rabbi-yehudah-b-ilai» b g) ↔
    (a = .labor → b = .labor) := by
  constructor
  · intro h ha
    exact (h .corner ⟨rfl,ha,by decide⟩).2.1
  · exact fun h _ k => ⟨rfl,h k.2.1,k.2.2⟩

end Talmud.HarvestShare
