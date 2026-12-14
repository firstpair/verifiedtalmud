import VerifiedTalmud.Catalog
/-! 26b:24. Record false for setting upright and true for overturning, as the paragraph assigns them. The paragraph gives Abba bar Marta a second patronymic. The model treats both names as one person. -/
namespace Talmud.RavaAbbaBedPractice
open Catalog

def words : List String := ["רבא", "איתרע", "ביה", "מילתא", "על", "לגביה", "אבא", "בר", "מרתא", "דהוא", "אבא", "בר", "מניומי", "רבא", "זקיף", "אבא", "בר", "מרתא", "כפי", "אמר", "כמה", "לית", "ביה", "דעתא", "להאי", "צורבא", "מרבנן"]

abbrev overturned (p : Person) : Option Bool := if p = «rava» then some false else if p = «abba-b-marta» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «abba-b-marta» then decide ((words.drop 6).take 3 = ["אבא", "בר", "מרתא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abba-b-marta» = true ∧
     (words.drop 13).take 6 = ["רבא", "זקיף", "אבא", "בר", "מרתא", "כפי"]) ∧
    (overturned «rava» = some false ∧ overturned «abba-b-marta» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abba-b-marta» = true ∧
     (words.drop 6).take 7 = ["אבא", "בר", "מרתא", "דהוא", "אבא", "בר", "מניומי"]) ∧
    (overturned «rava» ≠ overturned «abba-b-marta») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAbbaBedPractice
