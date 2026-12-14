import VerifiedTalmud.Catalog
/-! 40a:8. The first flag marks a habit, the second that the fish are small. Only one accustomed to small fish is protected. Small fish make the whole body flourish, grow and be healthy: three benefits. -/
namespace Talmud.SmallFishForHealth
open Catalog

def words : List String := ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "הרגיל", "בדגים", "קטנים", "אינו", "בא", "לידי", "חולי", "מעים", "ולא", "עוד", "אלא", "שדגים", "קטנים", "מפרין", "ומרבין", "ומברין", "כל", "גופו", "של", "אדם"]

abbrev protectedFromIllness (habitual smallFish : Bool) : Bool := habitual && smallFish
abbrev benefits (habitual smallFish : Bool) : Nat := if habitual && smallFish then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 0).take 5 = ["אמר", "רב", "חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 3).take 4 = ["בר", "אשי", "אמר", "רב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 8 = ["הרגיל", "בדגים", "קטנים", "אינו", "בא", "לידי", "חולי", "מעים"]) ∧
    (protectedFromIllness true true = true ∧ protectedFromIllness false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 7 = ["מפרין", "ומרבין", "ומברין", "כל", "גופו", "של", "אדם"]) ∧
    (benefits true true = 3 ∧ benefits h false = 0) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SmallFishForHealth
