import VerifiedTalmud.Catalog
/-! 76b:13. The first flag says the weapon is iron, the second that it pierces. Iron kills in any amount, so no measure is given. It applies only to iron and only when it pierces. -/
namespace Talmud.IronKillsInAnyAmount
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "רבי", "אומר", "גלוי", "וידוע", "לפני", "מי", "שאמר", "והיה", "העולם", "שהברזל", "ממית", "בכל", "שהוא", "לפיכך", "לא", "נתנה", "תורה", "בו", "שיעור", "והני", "מילי", "דברזיה", "מיברז:"]

abbrev liableWithoutMeasure (iron pierces : Bool) : Bool := iron && pierces

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 4 = ["שהברזל", "ממית", "בכל", "שהוא"]) ∧
    (liableWithoutMeasure true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 22).take 4 = ["והני", "מילי", "דברזיה", "מיברז:"]) ∧
    (liableWithoutMeasure a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IronKillsInAnyAmount
