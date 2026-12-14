import VerifiedTalmud.Catalog
/-! 32b:19–21. As it is written, in Hebrew; flags: recited in Hebrew, and Rabbi’s view. In any language that one understands. -/
namespace Talmud.ShemaInAnyLanguage
open Catalog

def paragraph19 : List String := ["תנו", "רבנן", "קרית", "שמע", "ככתבה", "דברי", "רבי", "וחכמים", "אומרים", "בכל", "לשון"]
def paragraph20 : List String := ["מאי", "טעמא", "דרבי", "אמר", "קרא", "(דברים", "ו,", "ו)", "והיו", "בהווייתן", "יהו"]
def paragraph21 : List String := ["ורבנן", "אמר", "קרא", "שמע", "בכל", "לשון", "שאתה", "שומע"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev valid (inHebrew rabbiView : Bool) : Bool := inHebrew || !rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 3 = ["דברי", "רבי", "וחכמים"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 5 = ["קרית", "שמע", "ככתבה", "דברי", "רבי"]) ∧
    (valid h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 22).take 8 = ["ורבנן", "אמר", "קרא", "שמע", "בכל", "לשון", "שאתה", "שומע"]) ∧
    (valid h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ShemaInAnyLanguage
