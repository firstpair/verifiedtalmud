import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56a:5–7. The first flag marks a row of sea squill, the second a convert’s estate. Rabbi Asi bar Ḥanina, cited by Rav Aḥa bar Avya, has no catalog entry. Only towns on the borders, not towns inside a tribe’s portion. -/
namespace Talmud.SquillRowsAndJoshuasBorders
open Catalog

def paragraph5 : List String := ["יתיב", "רב", "אחא", "בר", "עויא", "קמיה", "דר'", "אסי", "ויתיב", "וקאמר", "משמיה", "דר'", "אסי", "בר", "חנינא", "חצובא", "מפסיק", "בנכסי", "הגר"]
def paragraph6 : List String := ["מאי", "חצובא", "אמר", "רב", "יהודה", "אמר", "רב", "שבו", "תיחם", "יהושע", "לישראל", "את", "הארץ"]
def paragraph7 : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "לא", "מנה", "יהושע", "אלא", "עיירות", "העומדות", "על", "הגבולין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev separates (squillRow convertsProperty : Bool) := squillRow && convertsProperty
abbrev listedByJoshua (onBorder insidePortion : Bool) := onBorder && !insidePortion

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-avya» then decide ((words.drop 2).take 3 = ["אחא", "בר", "עויא"]) else
  if p = «rabbi-assi» then decide ((words.drop 7).take 2 = ["אסי", "ויתיב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 4 = ["יהודה", "אמר", "רב", "שבו"]) else
  if p = «rav» then decide ((words.drop 25).take 3 = ["רב", "שבו", "תיחם"]) else
  if p = «joshua» then decide ((words.drop 28).take 2 = ["יהושע", "לישראל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-aha-b-avya» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 15).take 4 = ["חצובא", "מפסיק", "בנכסי", "הגר"]) ∧
    (separates false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-avya» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 41).take 4 = ["עיירות", "העומדות", "על", "הגבולין"]) ∧
    (listedByJoshua true false = true ∧ listedByJoshua false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SquillRowsAndJoshuasBorders
