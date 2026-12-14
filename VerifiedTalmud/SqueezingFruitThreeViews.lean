import VerifiedTalmud.Catalog
/-! 143b:3–4. A true flag marks olives and grapes. That version adds the sages’ concession for other fruit, so the two rules coincide. -/
namespace Talmud.SqueezingFruitThreeViews
open Catalog

def paragraph3 : List String := ["אין", "סוחטין", "את", "הפירות:", "אמר", "רב", "יהודה", "אמר", "שמואל", "מודה", "היה", "רבי", "יהודה", "לחכמים", "בזיתים", "וענבים", "מ\"ט", "כיון", "דלסחיטה", "נינהו", "יהיב", "דעתיה", "ועולא", "אמר", "רב", "חלוק", "היה", "ר'", "יהודה", "אף", "בזיתים", "וענבים", "ורבי", "יוחנן", "אמר", "הלכה", "כרבי", "יהודה", "בשאר", "פירות", "ואין", "הלכה", "כרבי", "יהודה", "בזיתים", "וענבים"]
def paragraph4 : List String := ["אמר", "רבה", "אמר", "רב", "יהודה", "אמר", "שמואל", "מודה", "היה", "רבי", "יהודה", "לחכמים", "בזיתים", "וענבים", "ומודים", "חכמים", "לרבי", "יהודה", "בשאר", "פירות"]

def words : List String := paragraph3 ++ paragraph4
abbrev yehudaPermits (olivesGrapes : Bool) := !olivesGrapes
abbrev sagesPermit (olivesGrapes : Bool) := !olivesGrapes

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  if p = «ulla» then decide ((words.drop 22).take 1 = ["ועולא"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 4 = ["מודה", "היה", "רבי", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 7 = ["מודה", "היה", "רבי", "יהודה", "לחכמים", "בזיתים", "וענבים"]) ∧
    (yehudaPermits o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 60).take 6 = ["ומודים", "חכמים", "לרבי", "יהודה", "בשאר", "פירות"]) ∧
    (yehudaPermits o = sagesPermit o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SqueezingFruitThreeViews
