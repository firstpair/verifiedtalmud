import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67b:14. Use the relational designation for the performer. Karna occurs within the identification of his father. Identify the rolls of silk by their wording in Ashi’s account without asserting a supernatural cause. -/
namespace Talmud.AshisReportAboutKarnasFather
open Catalog

def words : List String := ["אמר", "רב", "אשי", "חזינא", "ליה", "לאבוה", "דקרנא", "דנפיץ", "ושדי", "כריכי", "דשיראי", "מנחיריה"]

abbrev observer := «rav-ashi»
abbrev performer := «father-of-karna»
abbrev roles := [observer,performer]
abbrev objects := (words.drop 9).take 2

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «father-of-karna» then decide ((words.drop 5).take 2 = ["לאבוה", "דקרנא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «father-of-karna» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "אשי", "חזינא", "ליה", "לאבוה", "דקרנא"]) ∧
    (roles = [«rav-ashi»,«father-of-karna»] ∧ roles.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «father-of-karna» = true ∧
     (words.drop 5).take 7 = ["לאבוה", "דקרנא", "דנפיץ", "ושדי", "כריכי", "דשיראי", "מנחיריה"]) ∧
    (performer ≠ observer ∧ objects = ["כריכי","דשיראי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshisReportAboutKarnasFather
