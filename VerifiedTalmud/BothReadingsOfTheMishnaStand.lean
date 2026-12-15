import VerifiedTalmud.Catalog
/-! 61a:6–7. The flags mark a resident of a small city and that he placed his eiruv inside the large city. On this reading the mishna speaks of one who placed his eiruv, who walks the whole city. Same flags. It speaks of one who measures, who may not walk the whole large city. -/
namespace Talmud.BothReadingsOfTheMishnaStand
open Catalog

def paragraph6 : List String := ["אמר", "רב", "נחמן", "מאן", "דתני", "אנשי", "לא", "משתבש", "ומאן", "דתני", "אין", "אנשי", "לא", "משתבש"]
def paragraph7 : List String := ["מאן", "דתני", "אנשי", "לא", "משתבש", "דמוקים", "לה", "בנותן", "ומאן", "דתני", "אין", "אנשי", "לא", "משתבש", "דמוקים", "לה", "במודד"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayWalkAll (smallCityResident placedEruvInside : Bool) : Bool := !smallCityResident || placedEruvInside

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 5 = ["מאן", "דתני", "אנשי", "לא", "משתבש"]) ∧
    (mayWalkAll s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 9 = ["ומאן", "דתני", "אין", "אנשי", "לא", "משתבש", "דמוקים", "לה", "במודד"]) ∧
    (mayWalkAll true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothReadingsOfTheMishnaStand
