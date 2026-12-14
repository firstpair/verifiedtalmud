import VerifiedTalmud.Catalog
/-! 13b:15. Record the attribution in this paragraph. He is taken as the elder sage of that name, a disciple of Rav. The chain has a single link. -/
namespace Talmud.AddaReportsRav
open Catalog

def words : List String := ["כיצד", "מנפח", "אמר", "רב", "אדא", "בר", "אהבה", "אמר", "רב", "מנפח"]

abbrev source (p : Person) : Option Person := if p = «rav-adda-b-ahavah-(i)» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 4).take 3 = ["אדא", "בר", "אהבה"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "מנפח"]) else
  false

theorem textualCase  :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 7 = ["אמר", "רב", "אדא", "בר", "אהבה", "אמר", "רב"]) ∧
    (source «rav-adda-b-ahavah-(i)» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["כיצד", "מנפח"]) ∧
    (source «rav» = none ∧ source «rav-adda-b-ahavah-(i)» ≠ source «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddaReportsRav
