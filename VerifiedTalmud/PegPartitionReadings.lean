import VerifiedTalmud.Catalog
/-! 72a:7. Only the explicit scope of each transmission is recorded. -/
namespace Talmud.PegPartitionReadings
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "נחמן", "מחלוקת", "במסיפס", "אבל", "במחיצה", "עשרה", "דברי", "הכל", "עירוב", "לכל", "חבורה", "וחבורה", "איכא", "דאמרי", "אמר", "ר\"נ", "אף", "במסיפס", "מחלוקת"]

def disputed (p : Person) (second pegs : Bool) : Option Bool :=
  if p ≠ «rav-nachman-b-yaakov» then none else if pegs then some true else if second then none else some false
theorem common : disputed «rav-nachman-b-yaakov» false true = disputed «rav-nachman-b-yaakov» true true ∧
    words[5]? = words[20]? ∧ words[19]? = some "אף" := by decide
theorem gap (pegs : Bool) : disputed «rav-nachman-b-yaakov» false pegs = disputed «rav-nachman-b-yaakov» true pegs ↔ pegs = true := by
  cases pegs <;> decide
theorem ten (n : Nat) : n ≥ 2 → n ≠ 1 ∧ disputed «rav-nachman-b-yaakov» false false = some false ∧
    (words.drop 11).take 4 = ["עירוב","לכל","חבורה","וחבורה"] := by
  intro h
  exact ⟨by omega,by decide,by decide⟩

end Talmud.PegPartitionReadings
