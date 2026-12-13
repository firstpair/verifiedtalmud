import VerifiedTalmud.Catalog
/-! 48a:4. The share has been assigned in writing. Test whether a further act of acquisition is needed. -/
namespace Talmud.NasiConveyance
open Catalog

def effective (p : Person) (nasi conveyed : Bool) :=
  conveyed = true ∨ (p = «rabbi-yehudah-b-ilai» ∧ nasi = true)
def sages (conveyed : Bool) := conveyed = true
theorem dispute (n c : Bool) :
    (effective «rabbi-yehudah-b-ilai» n c ∧ ¬ sages c) ↔ n = true ∧ c = false := by
  cases n <;> cases c <;> simp [effective,sages]
theorem change (c : Bool) :
    (effective «rabbi-yehudah-b-ilai» true c ↔ effective «rabbi-yehudah-b-ilai» false c) ↔ c = true := by
  cases c <;> simp [effective]

end Talmud.NasiConveyance
