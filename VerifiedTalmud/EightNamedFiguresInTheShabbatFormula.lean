import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67a:6–7. Follow the eight names identified by the aligned edition. The catalog entries are local to this literary passage. Compare the placement of Sharlai and Amarlai in the two texts. No efficacy is inferred. -/
namespace Talmud.EightNamedFiguresInTheShabbatFormula
open Catalog

def paragraph6 : List String := ["לסימטא", "לימא", "הכי", "בז", "בזייה", "מס", "מסייא", "כס", "כסייה", "שרלאי", "ואמרלאי", "אלין", "מלאכי", "דאישתלחו", "מארעא", "דסדום", "ולאסאה", "שחינא", "כאיבין", "בזך", "בזיך", "בזבזיך", "מסמסיך", "כמון", "כמיך", "עיניך", "ביך", "עינך", "ביך", "אתריך", "בך", "זרעיך", "כקלוט", "וכפרדה", "דלא", "פרה", "ולא", "רביא", "כך", "לא", "תפרה", "ולא", "תרבה", "בגופיה", "דפלוני", "בר", "פלונית"]
def paragraph7 : List String := ["לכיפה", "לימא", "הכי", "חרב", "שלופה", "וקלע", "נטושה", "לא", "שמיה", "יוכב", "חולין", "מכאובין"]

def words : List String := paragraph6 ++ paragraph7
abbrev figures := [«shabbat-67a-baz»,«shabbat-67a-bazya»,«shabbat-67a-mas»,«shabbat-67a-masya»,«shabbat-67a-kas»,«shabbat-67a-kasya»,«shabbat-67a-sharlai»,«shabbat-67a-amarlai»]
abbrev openingNames := (paragraph6.drop 3).take 8

def inPassage (p : Person) : Bool :=
  if p = «shabbat-67a-baz» then decide ((words.drop 3).take 1 = ["בז"]) else
  if p = «shabbat-67a-bazya» then decide ((words.drop 4).take 1 = ["בזייה"]) else
  if p = «shabbat-67a-mas» then decide ((words.drop 5).take 1 = ["מס"]) else
  if p = «shabbat-67a-masya» then decide ((words.drop 6).take 1 = ["מסייא"]) else
  if p = «shabbat-67a-kas» then decide ((words.drop 7).take 1 = ["כס"]) else
  if p = «shabbat-67a-kasya» then decide ((words.drop 8).take 1 = ["כסייה"]) else
  if p = «shabbat-67a-sharlai» then decide ((words.drop 9).take 1 = ["שרלאי"]) else
  if p = «shabbat-67a-amarlai» then decide ((words.drop 10).take 1 = ["ואמרלאי"]) else
  false

theorem textualCase  :
    (inPassage «shabbat-67a-baz» = true ∧
     inPassage «shabbat-67a-bazya» = true ∧
     inPassage «shabbat-67a-mas» = true ∧
     inPassage «shabbat-67a-masya» = true ∧
     inPassage «shabbat-67a-kas» = true ∧
     inPassage «shabbat-67a-kasya» = true ∧
     inPassage «shabbat-67a-sharlai» = true ∧
     inPassage «shabbat-67a-amarlai» = true ∧
     (words.drop 3).take 10 = ["בז", "בזייה", "מס", "מסייא", "כס", "כסייה", "שרלאי", "ואמרלאי", "אלין", "מלאכי"]) ∧
    (figures.Nodup ∧ figures.length = openingNames.length ∧ figures.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shabbat-67a-baz» = true ∧
     inPassage «shabbat-67a-bazya» = true ∧
     inPassage «shabbat-67a-mas» = true ∧
     inPassage «shabbat-67a-masya» = true ∧
     inPassage «shabbat-67a-kas» = true ∧
     inPassage «shabbat-67a-kasya» = true ∧
     inPassage «shabbat-67a-sharlai» = true ∧
     inPassage «shabbat-67a-amarlai» = true ∧
     (words.drop 9).take 4 = ["שרלאי", "ואמרלאי", "אלין", "מלאכי"] ∧
     (words.drop 47).take 3 = ["לכיפה", "לימא", "הכי"]) ∧
    (figures.drop 6 = [«shabbat-67a-sharlai»,«shabbat-67a-amarlai»] ∧ openingNames.drop 6 = ["שרלאי","ואמרלאי"] ∧ (paragraph7.drop 9).take 2 ≠ openingNames.drop 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightNamedFiguresInTheShabbatFormula
