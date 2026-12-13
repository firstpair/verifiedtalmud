import VerifiedTalmud.Catalog
/-! 69b:8–10. DILEMMA Following the root unconditionally and following it only to prohibit agree in both reported cases. -/
namespace Talmud.GrowthUnresolved
open Catalog

def reports (p q : Person) := (p = «rabbi-abahu» ∧ q = «rabbi-yochanan-b-napacha») ∨ (p = «rabbi-shmuel-b-nahmani» ∧ q = «rabbi-yonatan»)
def forbid (strictOnly root later : Bool) := root || (strictOnly && later)
def fitsReport (p q : Person) (policy : Bool) :=
  reports p q ∧ forbid policy true false = true

theorem both (policy : Bool) : fitsReport «rabbi-abahu» «rabbi-yochanan-b-napacha» policy ∧ fitsReport «rabbi-shmuel-b-nahmani» «rabbi-yonatan» policy := by
  cases policy <;> unfold fitsReport reports <;> decide

theorem separation : ∃ a b, fitsReport «rabbi-abahu» «rabbi-yochanan-b-napacha» a ∧ fitsReport «rabbi-shmuel-b-nahmani» «rabbi-yonatan» b ∧
    forbid a false true ≠ forbid b false true :=
  ⟨true,false,(both true).1,(both false).2,by decide⟩

end Talmud.GrowthUnresolved
