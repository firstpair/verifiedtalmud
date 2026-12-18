import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13a:1. The first flag marks stalks brought in to make dough, the second casual eating. He may snack on them exempt from tithes. The flags mark the two sources. One follows Rabbi (Yehuda HaNasi), the other Rabbi Yosei son of Rabbi Yehuda. -/
namespace Talmud.StalksBroughtInForDough
open Catalog

def words : List String := ["הא", "רבי", "הא", "ר'", "יוסי", "בר'", "יהודה", "דתניא", "הכניס", "שבלין", "לעשות", "מהן", "עיסה", "אוכל", "מהן", "עראי", "ופטור"]

abbrev exemptSnack (forDough casual : Bool) : Bool := forDough && casual
abbrev sources (first second : Bool) : Nat := (if first then 1 else 0) + (if second then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 4).take 1 = ["יוסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase  :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 9 = ["הכניס", "שבלין", "לעשות", "מהן", "עיסה", "אוכל", "מהן", "עראי", "ופטור"]) ∧
    (exemptSnack true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 3 = ["הא", "רבי", "הא"]) ∧
    (sources true true = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StalksBroughtInForDough
