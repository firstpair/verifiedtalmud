import VerifiedTalmud.Catalog
/-! 43b:21–22. The baraita derives it from “or a man” (Leviticus 22:4); the model includes the toucher when the derivation is made. If one derives entirely from the source, the toucher takes the creeping thing’s lentil measure; if one derives and keeps the law in its place, he does not. -/
namespace Talmud.SemenTouchedDeriveFully
open Catalog

def paragraph21 : List String := ["אמר", "רב", "פפא", "כתנאי", "מנין", "לרבות", "נוגע", "בש\"ז", "ת\"ל", "(ויקרא", "כב,", "ד)", "או", "איש"]
def paragraph22 : List String := ["ופליגי", "תנאי", "בעלמא", "דאיכא", "דאמרי", "דון", "מינה", "ומינה", "ואיכא", "דאמרי", "דון", "מינה", "ואוקי", "באתרא"]

def words : List String := paragraph21 ++ paragraph22
abbrev toucherIncluded (verseOrMan derived : Bool) := verseOrMan && derived
abbrev touchMeasureIsLentil (deriveFully sourceIsCreepingThing : Bool) := deriveFully && sourceIsCreepingThing

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 3 = ["מנין", "לרבות", "נוגע"]) ∧
    (toucherIncluded true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 11 = ["דאיכא", "דאמרי", "דון", "מינה", "ומינה", "ואיכא", "דאמרי", "דון", "מינה", "ואוקי", "באתרא"]) ∧
    (touchMeasureIsLentil f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SemenTouchedDeriveFully
