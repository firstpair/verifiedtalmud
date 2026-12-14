import VerifiedTalmud.Catalog
/-! 81a:12. Grain 1 is rice, 2 millet; the flag marks Mar Ukva’s explanation. As Rabbi Zeira reported it, both breads serve for an eiruv. Mar Ukva says Shmuel explained to him that rice bread serves and millet bread does not. -/
namespace Talmud.RiceBreadAndMilletBread
open Catalog

def words : List String := ["א\"ר", "זירא", "אמר", "שמואל", "מערבין", "בפת", "אורז", "ובפת", "דוחן", "אמר", "מר", "עוקבא", "לדידי", "מיפרשא", "לי", "מיניה", "דמר", "שמואל", "בפת", "אורז", "מערבין", "ובפת", "דוחן", "אין", "מערבין"]

abbrev validEiruv (grain : Nat) (explained : Bool) : Bool := grain == 1 || (grain == 2 && !explained)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  if p = «mar-ukva» then decide ((words.drop 10).take 2 = ["מר", "עוקבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 4).take 5 = ["מערבין", "בפת", "אורז", "ובפת", "דוחן"]) ∧
    (validEiruv 1 false = true ∧ validEiruv 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 18).take 7 = ["בפת", "אורז", "מערבין", "ובפת", "דוחן", "אין", "מערבין"]) ∧
    (validEiruv 1 true = true ∧ validEiruv 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RiceBreadAndMilletBread
