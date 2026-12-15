import VerifiedTalmud.Catalog
/-! 38a:6. The input is the number of items; the flag says one follows Rabbi Meir that the wording is a generalization. Rabbi Yehuda calls it a detail, so each item carries its own liability. Shmuel infers this from the baraita, Rabbi Yoḥanan from the mishna. Rabbi Meir calls it a generalization, so there is one liability however many items. -/
namespace Talmud.GeneralOrDetailForMeirAndYehuda
open Catalog

def words : List String := ["במאי", "קמיפלגי", "שמואל", "דייק", "מברייתא", "ור'", "יוחנן", "דייק", "ממתניתין", "שמואל", "דייק", "מברייתא", "מדקאמר", "רבי", "יהודה", "ולא", "לך", "פרטא", "הוי", "מכלל", "דשמעיה", "לר'", "מאיר", "דאמר", "כללא", "הוי", "ואמר", "ליה", "ר'", "יהודה", "פרטא", "הוי"]

abbrev oathsLiable (items : Nat) (meirGeneral : Bool) : Nat := if meirGeneral then 1 else items

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["ור'", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 21).take 2 = ["לר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 4 = ["ולא", "לך", "פרטא", "הוי"]) ∧
    (oathsLiable 3 false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 3 = ["דאמר", "כללא", "הוי"]) ∧
    (oathsLiable n true = 1) := by
  refine ⟨by decide, ?_⟩
  simp [oathsLiable]

end Talmud.GeneralOrDetailForMeirAndYehuda
