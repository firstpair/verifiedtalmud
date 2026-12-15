import VerifiedTalmud.Catalog
/-! 56b:7–8. The first flag marks handing over to the shepherd’s own assistant, the second Rava’s rule that a bailee who hands over to another bailee is liable. It is the shepherd’s way to hand over to his assistant, so that is no breach. The first flag marks handing over to one’s own assistant, the second Rava’s rule. Rava holds a bailee who handed over to another bailee liable; the Gemara answers that the mishna may only describe the usual case. -/
namespace Talmud.ShepherdHandsOverToHisAssistant
open Catalog

def paragraph7 : List String := ["איכא", "דאמרי", "מדקתני", "מסרה", "לרועה", "ולא", "קתני", "מסרה", "לאחר", "ש\"מ", "מאי", "מסרה", "לרועה", "מסר", "רועה", "לברזיליה", "דאורחיה", "דרועה", "למימסר", "לברזיליה", "אבל", "לאחר", "לא"]
def paragraph8 : List String := ["לימא", "מסייע", "ליה", "לרבא", "דאמר", "רבא", "שומר", "שמסר", "לשומר", "חייב", "אמרי", "לא", "דלמא", "אורחא", "דמילתא", "קתני", "והוא", "הדין", "לאחר:"]

def words : List String := paragraph7 ++ paragraph8
abbrev liableHandover (toOwnAssistant ravaRule : Bool) : Bool := !toOwnAssistant && ravaRule

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 27).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 4 = ["דאורחיה", "דרועה", "למימסר", "לברזיליה"]) ∧
    (liableHandover true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 29).take 4 = ["שומר", "שמסר", "לשומר", "חייב"]) ∧
    (liableHandover false true = true ∧ liableHandover false false = false ∧ liableHandover true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShepherdHandsOverToHisAssistant
