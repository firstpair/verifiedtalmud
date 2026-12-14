import VerifiedTalmud.Catalog
/-! 95b:1. Rabbi Shimon (the Tanna, taken as Rabbi Shimon bar Yoḥai) treats it as detached for all matters except susceptibility of seeds to impurity. The flags mark his view and a question of impurity. The Torah extended purity to seeds (“upon any sowing seed which is to be sown”), so for impurity even Rabbi Shimon treats the pot as attached. -/
namespace Talmud.PerforatedPotDetachedExceptForImpurity
open Catalog

def words : List String := ["אלא", "להכשיר", "זרעים", "בלבד", "א\"ל", "לכל", "מילי", "רבי", "שמעון", "כתלוש", "משוי", "ליה", "ושאני", "לענין", "טומאה", "דהתורה", "ריבתה", "טהרה", "אצל", "זרעים", "שנאמר", "(ויקרא", "יא,", "לז)", "על", "כל", "זרע", "זרוע", "אשר", "יזרע"]

abbrev asDetached (shimon impurity : Bool) := shimon && !impurity

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 4 = ["לכל", "מילי", "רבי", "שמעון"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 5 = ["רבי", "שמעון", "כתלוש", "משוי", "ליה"]) ∧
    (asDetached s i = true ↔ s = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["דהתורה", "ריבתה", "טהרה", "אצל", "זרעים"]) ∧
    (asDetached true true = false ∧ asDetached true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PerforatedPotDetachedExceptForImpurity
