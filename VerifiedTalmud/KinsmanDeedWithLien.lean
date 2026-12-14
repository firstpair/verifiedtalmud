import VerifiedTalmud.Catalog
/-! 37a:12–13. True means the Sabbatical year cancels the debt. Rabbi Asi first says it does not, and Rabbi Yoḥanan says it does. A true flag means the ruling rests only on a comparison drawn by the scholars. -/
namespace Talmud.KinsmanDeedWithLien
open Catalog

def paragraph12 : List String := ["קריביה", "דר'", "אסי", "הוה", "ליה", "ההוא", "שטרא", "דהוה", "כתיב", "ביה", "אחריות", "נכסים", "אתא", "לקמיה", "דר'", "אסי", "אמר", "ליה", "משמט", "או", "אינו", "משמט", "א\"ל", "אינו", "משמט", "שבקיה", "ואתא", "לקמיה", "דר'", "יוחנן", "א\"ל", "משמט"]
def paragraph13 : List String := ["אתא", "ר'", "אסי", "לקמיה", "דר'", "יוחנן", "א\"ל", "משמט", "או", "אינו", "משמט", "אמר", "ליה", "משמט", "והא", "מר", "הוא", "דאמר", "אינו", "משמט", "א\"ל", "וכי", "מפני", "שאנו", "מדמין", "נעשה", "מעשה", "א\"ל", "והתני'", "כוותיה", "דמר", "א\"ל", "דלמא", "ההיא", "בית.", "שמאי", "היא", "דאמרי", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]

def words : List String := paragraph12 ++ paragraph13
abbrev answersDiffer (first second : Bool) := first != second
abbrev actUpon (onlyInference : Bool) := !onlyInference

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 2).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a y : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["שטרא", "דהוה", "כתיב", "ביה", "אחריות", "נכסים"]) ∧
    (answersDiffer a y = true ↔ a ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases y <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 6 = ["וכי", "מפני", "שאנו", "מדמין", "נעשה", "מעשה"]) ∧
    (actUpon i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.KinsmanDeedWithLien
