import VerifiedTalmud.Catalog
/-! 39a:6. Treat each listed word as one textual entry. Follow the index for the school of Samuel where the honorific is parenthesized. Count names as written without assuming eight distinct botanical species. -/
namespace Talmud.TwoMoreKindsOfHazeret
open Catalog

def words : List String := ["תני", "דבי", "(ר')", "שמואל", "אלו", "ירקות", "שאדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח", "בחזרת", "בעולשין", "ובתמכא", "ובחרבינין", "ובחרגינין", "ובהרדופנין", "ר'", "יהודה", "אומר", "אף", "חזרת", "יולין", "וחזרת", "גלין", "כיוצא", "בהן"]

abbrev common := (words.drop 12).take 6
abbrev additions := [(words.drop 22).take 2,(words.drop 24).take 2]

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 6 = ["בחזרת", "בעולשין", "ובתמכא", "ובחרבינין", "ובחרגינין", "ובהרדופנין"]) ∧
    (common = ["בחזרת","בעולשין","ובתמכא","ובחרבינין","ובחרגינין","ובהרדופנין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 7 = ["אף", "חזרת", "יולין", "וחזרת", "גלין", "כיוצא", "בהן"]) ∧
    (additions = [["חזרת","יולין"],["וחזרת","גלין"]] ∧ common.length + additions.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMoreKindsOfHazeret
