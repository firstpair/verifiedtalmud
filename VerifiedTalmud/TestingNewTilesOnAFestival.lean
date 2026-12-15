import VerifiedTalmud.Catalog
/-! 34a:4. Rabba bar bar Ḥana transmits the qualification about new tiles. The pair gives reporter then source. The first heating would test whether they crack. The predicate describes this concern without ruling on other reasons for forbidding heating. -/
namespace Talmud.TestingNewTilesOnAFestival
open Catalog

def words : List String := ["אמר", "ליה", "תנינא", "אין", "מלבנין", "את", "הרעפים", "לצלות", "בהן", "והוינן", "בה", "מאי", "קא", "עביד", "ואמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הכא", "ברעפים", "חדשים", "עסקינן", "מפני", "שצריך", "לבדקן"]

abbrev report : Person × Person := («rabbah-bar-bar-chanah»,«rabbi-yochanan-b-napacha»)
abbrev testingConcern (newTile needsTest : Bool) := newTile && needsTest

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 15).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 11 = ["ואמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הכא", "ברעפים", "חדשים", "עסקינן"]) ∧
    (report = («rabbah-bar-bar-chanah»,«rabbi-yochanan-b-napacha») ∧ testingConcern true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n t : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 3 = ["מפני", "שצריך", "לבדקן"]) ∧
    (testingConcern true t = t ∧ testingConcern n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases t <;> decide

end Talmud.TestingNewTilesOnAFestival
