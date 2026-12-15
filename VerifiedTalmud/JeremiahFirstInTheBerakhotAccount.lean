import VerifiedTalmud.Catalog
/-! 61a:15. Retain three alternative speakers in textual order without constructing a transmission chain. Distinguish the question about closing the flesh from the interpretation accepted without that question. -/
namespace Talmud.JeremiahFirstInTheBerakhotAccount
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "פרצוף", "היינו", "דכתיב", "(בראשית", "ב,", "כא)", "ויסגור", "בשר", "תחתנה", "אלא", "למאן", "דאמר", "זנב", "מאי", "ויסגור", "בשר", "תחתנה", "א\"ר", "ירמיה", "ואיתימא", "רב", "זביד", "ואיתימא", "רב", "נחמן", "בר", "יצחק", "לא", "נצרכה", "אלא", "למקום", "חתך"]

abbrev readings := [«rabbi-yirmeyah»,«rav-zevid»,«rav-nahman-b-yitzhak»]
abbrev needsSite (face : Bool) := !face

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 21).take 1 = ["ירמיה"]) else
  if p = «rav-zevid» then decide ((words.drop 23).take 2 = ["רב", "זביד"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 26).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 10 = ["א\"ר", "ירמיה", "ואיתימא", "רב", "זביד", "ואיתימא", "רב", "נחמן", "בר", "יצחק"]) ∧
    (readings.head? = some «rabbi-yirmeyah» ∧ readings.drop 1 = [«rav-zevid»,«rav-nahman-b-yitzhak»] ∧ «rabbi-yirmeyah» ≠ «rav-zevid») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 4 = ["בשלמא", "למאן", "דאמר", "פרצוף"] ∧
     (words.drop 12).take 4 = ["אלא", "למאן", "דאמר", "זנב"] ∧
     (words.drop 30).take 5 = ["לא", "נצרכה", "אלא", "למקום", "חתך"]) ∧
    (needsSite f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.JeremiahFirstInTheBerakhotAccount
