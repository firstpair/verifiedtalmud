import VerifiedTalmud.Catalog
/-! 5b:7. DISTINCTION Compare the maker and subject of an assessment for the non-Jew in this Mishnah, distinguishing fixed and voluntary monetary valuation. -/
namespace Talmud.TwoValuationRoles
open Catalog

def eligible (p : Person) (fixed maker : Bool) :=
  fixed = false ∨ (p = «rabbi-meir» ∧ maker = false) ∨ (p = «rabbi-yehudah-b-ilai» ∧ maker = true)

theorem reverse (f m : Bool) : eligible «rabbi-meir» f m ↔ eligible «rabbi-yehudah-b-ilai» f (!m) := by
  cases m <;> simp [eligible,show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]

theorem shared (f m : Bool) : (eligible «rabbi-meir» f m ∧ eligible «rabbi-yehudah-b-ilai» f m) ↔ f = false := by
  cases m <;> simp [eligible,show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]

end Talmud.TwoValuationRoles
