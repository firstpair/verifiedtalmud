import VerifiedTalmud.Catalog
/-! 118b:7. The aligned explanation specifies transmission in both directions without contributing to the requisite measure. Hold transmission in both directions fixed. Ḥaviva’s comparison depends on absence of contribution to the measure. -/
namespace Talmud.HavivaClassifiesByFunction
open Catalog

def words : List String := ["רב", "חביבא", "אמר", "שאני", "שומר", "דנבלה", "כיון", "דמעשה", "יד", "קא", "עביד", "איד", "שדינן", "ליה"]

abbrev likeHandle (imports exports joins : Bool) := imports && exports && !joins

def inPassage (p : Person) : Bool :=
  if p = «rav-haviva» then decide ((words.drop 0).take 2 = ["רב", "חביבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-haviva» = true ∧
     (words.drop 3).take 3 = ["שאני", "שומר", "דנבלה"] ∧
     (words.drop 6).take 5 = ["כיון", "דמעשה", "יד", "קא", "עביד"]) ∧
    (likeHandle true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «rav-haviva» = true ∧
     (words.drop 11).take 3 = ["איד", "שדינן", "ליה"]) ∧
    (likeHandle true true j = true ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.HavivaClassifiesByFunction
