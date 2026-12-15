import VerifiedTalmud.Catalog
/-! 49a:3–4. Consider the two possible assignments where a girl is first in one family and a boy first in the other. Collection requires liability in both assignments. With two first births and only one girl the same father necessarily owes at least one redemption. -/
namespace Talmud.TwoFathersAndThreeInfants
open Catalog

def paragraph3 : List String := ["זכר", "ונקבה", "אין", "כאן", "לכהן", "כלום:", "תנא", "רב", "הונא", "שני", "זכרים", "ונקבה", "אין", "כאן", "לכהן", "כלום"]
def paragraph4 : List String := ["ותנא", "דידן", "כיון", "דבשני", "אנשים", "הוא", "דמשכחת", "לה", "באיש", "אחד", "ושתי", "נשים", "לא", "משכחת", "לה", "לא", "מתני", "ליה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev owes (sameFather girlFirstInThisHouse : Bool) := sameFather || !girlFirstInThisHouse
abbrev collectible (sameFather : Bool) := owes sameFather true && owes sameFather false

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 10 = ["תנא", "רב", "הונא", "שני", "זכרים", "ונקבה", "אין", "כאן", "לכהן", "כלום"]) ∧
    ((owes false g || owes false (!g)) = true ∧ collectible false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 18).take 13 = ["כיון", "דבשני", "אנשים", "הוא", "דמשכחת", "לה", "באיש", "אחד", "ושתי", "נשים", "לא", "משכחת", "לה"]) ∧
    (collectible true = true ∧ collectible true ≠ collectible false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoFathersAndThreeInfants
