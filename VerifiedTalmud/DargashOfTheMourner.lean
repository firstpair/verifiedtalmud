import VerifiedTalmud.Catalog
/-! 27a:6. The first flag marks a bed set aside for garments, the second a dargash. Handling 0 is overturning, 1 standing it up, the first Tanna’s ruling, and 2 untying its straps so it falls of itself, Rabban Shimon ben Gamliel’s. He is taken to be Rabban Shimon ben Gamliel of Usha, the father of Rabbi. -/
namespace Talmud.DargashOfTheMourner
open Catalog

def words : List String := ["ואם", "היתה", "מטה", "המיוחדת", "לכלים", "אין", "צריך", "לכפותה", "דרגש", "אין", "צריך", "לכפותו", "אלא", "זוקפו", "רבן", "שמעון", "בן", "גמליאל", "אומר", "דרגש", "מתיר", "את", "קרביטיו", "והוא", "נופל", "מאיליו"]

abbrev handling (isDargash rsbgView : Bool) : Nat := if !isDargash then 0 else if rsbgView then 2 else 1
abbrev mustOverturn (forGarments isDargash : Bool) := !forGarments && !isDargash

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 8 = ["ואם", "היתה", "מטה", "המיוחדת", "לכלים", "אין", "צריך", "לכפותה"]) ∧
    (mustOverturn true d = false ∧ mustOverturn false true = false ∧ mustOverturn false false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 7 = ["דרגש", "מתיר", "את", "קרביטיו", "והוא", "נופל", "מאיליו"]) ∧
    (handling true false = 1 ∧ handling true true = 2 ∧ handling false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DargashOfTheMourner
