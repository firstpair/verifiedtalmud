import VerifiedTalmud.Catalog
/-! 4b:17. Town 0 is Bar Hamdakh, whose river Abaye let them clear of branches; town 1 is Sekhavta, where Rabbi Yirmeya let them dredge a blocked river; any other is Mata Meḥasya, where Rav Ashi let them dam the Burnitz. The first flag marks a river many drink from, the second the mishna’s permission for all needs of the public. -/
namespace Talmud.ClearingRiversOnTheIntermediateDays
open Catalog

def words : List String := ["אביי", "שרא", "לבני", "בר", "המדך", "לשחופי", "נהרא", "רבי", "ירמיה", "שרא", "להו", "לבני", "סכותא", "למיכרא", "נהרא", "טמימא", "רב", "אשי", "שרא", "להו", "לבני", "מתא", "מחסיא", "לאקדוחי", "נהר", "בורניץ", "אמר", "כיון", "דשתו", "מיניה", "רבים", "כרבים", "דמי", "ותנן", "עושין", "כל", "צורכי", "רבים:"]

def permitter (town : Nat) : Person := if town = 0 then «abaye» else if town = 1 then «rabbi-yirmeyah» else «rav-ashi»
abbrev publicWork (manyDrink needOfMany : Bool) := manyDrink && needOfMany

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "שרא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 3 = ["רבי", "ירמיה", "שרא"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 3 = ["רב", "אשי", "שרא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 7 = ["רב", "אשי", "שרא", "להו", "לבני", "מתא", "מחסיא"]) ∧
    (permitter 0 = «abaye» ∧ permitter 1 = «rabbi-yirmeyah» ∧ permitter 2 = «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 27).take 6 = ["כיון", "דשתו", "מיניה", "רבים", "כרבים", "דמי"]) ∧
    (publicWork true true = true ∧ publicWork false n = false ∧ publicWork m false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases m <;> decide

end Talmud.ClearingRiversOnTheIntermediateDays
