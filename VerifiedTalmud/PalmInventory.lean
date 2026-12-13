import VerifiedTalmud.Catalog
/-! 69b:2. Separate explicit enumeration from transfer of the listed assets. -/
namespace Talmud.PalmInventory
open Catalog

def words : List String := ["דיקלין", "ותאלין", "והוצין", "וציצין"]

def listed (explicit : Bool) := if explicit then words else []
def transfers (p : Person) (explicit : Bool) := if p = «rav-yehudah-b-yechezkel» then words else listed explicit
theorem four : (transfers «rav-yehudah-b-yechezkel» false).length = 4 ∧ (transfers «rav-yehudah-b-yechezkel» true).Nodup := by decide
theorem effect (x : String) : x ∈ transfers «rav-yehudah-b-yechezkel» true ↔ x ∈ transfers «rav-yehudah-b-yechezkel» false := by simp [transfers]
theorem drafting : listed false ≠ listed true ∧ transfers «rav-yehudah-b-yechezkel» false = transfers «rav-yehudah-b-yechezkel» true := by decide

end Talmud.PalmInventory
