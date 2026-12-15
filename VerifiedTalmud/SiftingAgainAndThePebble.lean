import VerifiedTalmud.Catalog
/-! 29b:3. The first flag marks a second sifting, the second a Festival. The baraita taught before Ravina forbids it; a first sifting is not restricted by it. The first flag marks removing it by hand, the second Ravina’s ruling. Ravina said that is all the more forbidden, being like selecting; without his ruling the baraita would permit it. Plain Ravina is entered as ravina-(i). -/
namespace Talmud.SiftingAgainAndThePebble
open Catalog

def words : List String := ["תני", "תנא", "קמיה", "דרבינא", "אין", "שונין", "קמח", "ביום", "טוב", "אבל", "נפל", "צרור", "או", "קיסם", "בורר", "בידו", "אמר", "ליה", "כ\"ש", "דאסור", "דהוה", "ליה", "כבורר"]

abbrev maySift (secondTime festival : Bool) : Bool := !(secondTime && festival)
abbrev mayRemovePebble (byHand ravinaRules : Bool) : Bool := byHand && !ravinaRules

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 3).take 1 = ["דרבינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 4).take 5 = ["אין", "שונין", "קמח", "ביום", "טוב"]) ∧
    (maySift true true = false ∧ maySift false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 20).take 3 = ["דהוה", "ליה", "כבורר"]) ∧
    (mayRemovePebble h true = false ∧ mayRemovePebble true false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SiftingAgainAndThePebble
