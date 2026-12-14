import VerifiedTalmud.Catalog
/-! 74b:14–15. The flag marks a lost cloak. Rabba, following Rabban Shimon ben Gamliel, lets its value suffice; Rav Yosef, following the Rabbis, does not. The flags mark following Rabba and following Rabban Shimon ben Gamliel. The halakha follows Rabba but not Rabban Shimon here, which the alignment would make inconsistent. -/
namespace Talmud.CloakConditionRabbahAndRavYosef
open Catalog

def paragraph14 : List String := ["לימא", "רב", "יוסף", "דאמר", "כרבנן", "ורבה", "דאמר", "כרבן", "שמעון", "בן", "גמליאל"]
def paragraph15 : List String := ["ותיסברא", "והא", "קיימא", "לן", "הילכתא", "כוותיה", "דרבה", "ובהא", "אין", "הלכה", "כרבן", "שמעון", "בן", "גמליאל"]

def words : List String := paragraph14 ++ paragraph15
abbrev valueSuffices (p : Person) (cloakLost : Bool) : Bool := if p = «rabbah-b-nachmani» then cloakLost else false
abbrev consistent (followRabbah followShimon : Bool) := followRabbah == followShimon

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["לימא", "רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 2 = ["ורבה", "דאמר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 7).take 4 = ["כרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 11 = ["לימא", "רב", "יוסף", "דאמר", "כרבנן", "ורבה", "דאמר", "כרבן", "שמעון", "בן", "גמליאל"]) ∧
    (valueSuffices «rabbah-b-nachmani» c = c ∧ valueSuffices «rav-yosef-b-chiyya» c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 7 = ["ובהא", "אין", "הלכה", "כרבן", "שמעון", "בן", "גמליאל"]) ∧
    (consistent true false = false ∧ consistent r r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CloakConditionRabbahAndRavYosef
