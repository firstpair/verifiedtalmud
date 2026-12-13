import VerifiedTalmud.Catalog
/-! 6a:2. The mnemonic compares competing reports and leaves the actual ruling open. -/
namespace Talmud.SchoolsLocalLeniency
open Catalog

def words : List String := ["(איתמר)", "בבי", "רב", "אמרי", "רב", "שרי", "ושמואל", "אסר", "בנהרדעא", "אמרי", "רב", "אסר", "ושמואל", "שרי", "אמר", "רב", "נחמן", "בר", "יצחק", "וסימניך", "אלו", "מקילין", "לעצמן", "ואלו", "מקילין", "לעצמן"]

def named (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["רב", "שרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 2 = ["ושמואל", "אסר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false
def permits (nehardea shmuel : Bool) := nehardea == shmuel

theorem home (n : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    named «rav-nahman-b-yitzhak» = true ∧
    (words.drop 4).take 4 = ["רב", "שרי", "ושמואל", "אסר"] ∧
    (words.drop 10).take 4 = ["רב", "אסר", "ושמואל", "שרי"] ∧
    (permits n n = true ∧ permits n (!n) = false) := by
  cases n <;> decide

theorem reversal (s : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    named «rav-nahman-b-yitzhak» = true ∧
    (words.drop 20).take 6 = ["אלו", "מקילין", "לעצמן", "ואלו", "מקילין", "לעצמן"] ∧
    (permits true s ≠ permits false s) := by
  cases s <;> decide

end Talmud.SchoolsLocalLeniency
