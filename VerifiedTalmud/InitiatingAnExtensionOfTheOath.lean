import VerifiedTalmud.Catalog
/-! 49a:1. Both formulations except a hired worker. Hold other prerequisites for extending the oath fixed. Compare the two procedural readings without assigning the disputed initiative to a particular speaker. They separate only when the litigant made no request and the exception is absent. -/
namespace Talmud.InitiatingAnExtensionOfTheOath
open Catalog

def words : List String := ["לכל", "מגלגלין", "חוץ", "משכיר", "שאין", "מגלגלין", "רב", "חסדא", "אמר", "לכל", "אין", "מקילין", "חוץ", "משכיר", "דמקילין", "מאי", "בינייהו", "איכא", "בינייהו", "לפתוח", "לו:"]

abbrev extend128 (worker requested initiates : Bool) := !worker && (requested || initiates)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (r i : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["לכל", "מגלגלין", "חוץ", "משכיר", "שאין", "מגלגלין"] ∧
     (words.drop 6).take 9 = ["רב", "חסדא", "אמר", "לכל", "אין", "מקילין", "חוץ", "משכיר", "דמקילין"]) ∧
    (extend128 true r i = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem consequence (w r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 15).take 6 = ["מאי", "בינייהו", "איכא", "בינייהו", "לפתוח", "לו:"]) ∧
    (extend128 w r true ≠ extend128 w r false ↔ w = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.InitiatingAnExtensionOfTheOath
