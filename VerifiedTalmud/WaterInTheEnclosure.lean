import VerifiedTalmud.Catalog
/-! 24a:19–20. A true flag treats water like seeds, which cancel the enclosure’s status as a dwelling. Water is treated like trees and not like seeds, so the flag is false. -/
namespace Talmud.WaterInTheEnclosure
open Catalog

def paragraph19 : List String := ["קרפף", "יותר", "מבית", "סאתים", "שהוקף", "לדירה", "ונתמלא", "מים", "סבור", "רבנן", "למימר", "כזרעים", "דמו", "ואסיר"]
def paragraph20 : List String := ["אמר", "להו", "רב", "אבא", "(אבוה)", "דרב", "בריה", "דרב", "משרשיא", "הכי", "אמרינן", "משמיה", "דרבא", "מים", "כנטעים", "דמו", "ושרי"]

def words : List String := paragraph19 ++ paragraph20
abbrev mayCarry (waterLikeSeeds : Bool) := !waterLikeSeeds

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["סבור", "רבנן", "למימר", "כזרעים", "דמו", "ואסיר"]) ∧
    (mayCarry true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 4 = ["מים", "כנטעים", "דמו", "ושרי"]) ∧
    (mayCarry w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WaterInTheEnclosure
