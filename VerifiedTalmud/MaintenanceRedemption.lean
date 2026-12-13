import VerifiedTalmud.Catalog
/-! 32a:1. What becomes of the dead animals. -/
namespace Talmud.MaintenanceRedemption
open Catalog

def words : List String := ["מתני׳", "אחד", "קדשי", "מזבח", "ואחד", "קדשי", "בדק", "הבית", "אין", "משנין", "אותן", "מקדושה", "לקדושה", "ומקדישין", "אותן", "הקדש", "עילוי", "ומחרימין", "אותן", "ואם", "מתו", "יקברו", "רבי", "שמעון", "אומר", "קדשי", "בדק", "הבית", "אם", "מתו", "יפדו"]

def verdict (p0 : Person) (maintenanceException : Bool) :=
  if p0 = «shimon-bar-yochai» then words[if maintenanceException then 30 else 21]? else none
theorem casesInText : verdict «shimon-bar-yochai» true = some "יפדו" ∧ verdict «shimon-bar-yochai» false = some "יקברו" ∧
    (words.drop 25).take 3 = (words.drop 5).take 3 ∧ words[20]? = words[29]? := by decide
theorem recover (maintenanceException : Bool) :
    (verdict «shimon-bar-yochai» maintenanceException = some "יפדו" ↔ maintenanceException = true) ∧
    (verdict «shimon-bar-yochai» maintenanceException = some "יקברו" ↔ maintenanceException = false) := by
  cases maintenanceException <;> decide

end Talmud.MaintenanceRedemption
