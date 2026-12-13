import VerifiedTalmud.Catalog
/-! 35a:1. Two rulings and a distinction involving the possibility of resolving the facts. -/
namespace Talmud.JudicialChoice
open Catalog

def words : List String := ["דרב", "אמר", "יחלוקו", "ושמואל", "אמר", "שודא", "דדייני", "התם", "ליכא", "למיקם", "עלה", "דמילתא", "הכא", "איכא", "למיקם", "עלה", "דמילתא"]

def ruleFor (p : Person) :=
  if p = «rav» then (words.drop 2).take 1 else if p = «shmuel-(amora)» then (words.drop 5).take 2 else []
theorem rulings : ruleFor «rav» = ["יחלוקו"] ∧ ruleFor «shmuel-(amora)» = ["שודא","דדייני"] := by decide
theorem question : words.drop 14 = (words.drop 9).take 3 ∧ words[8]? = some "ליכא" ∧
    words[13]? = some "איכא" ∧ ruleFor «rav» ≠ ruleFor «shmuel-(amora)» := by decide

end Talmud.JudicialChoice
