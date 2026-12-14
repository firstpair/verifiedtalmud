import VerifiedTalmud.Catalog
/-! 10b:8–9. The eighth day is compared to the day heaven and earth were created. The flags mark its joy and any grief on it. Nadav and Avihu died on that day, so the day held grief. -/
namespace Talmud.EighthDayJoyAndGrief
open Catalog

def paragraph8 : List String := ["והכתיב", "(ויקרא", "ט,", "א)", "ויהי", "ביום", "השמיני", "ותניא", "אותו", "היום", "היתה", "שמחה", "לפני", "הקדוש", "ברוך", "הוא", "כיום", "שנבראו", "בו", "שמים", "וארץ", "כתיב", "הכא", "ויהי", "ביום", "השמיני", "וכתיב", "התם", "(בראשית", "א,", "ה)", "ויהי", "(בקר)", "יום", "אחד"]
def paragraph9 : List String := ["הא", "שכיב", "נדב", "ואביהוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev refutes (joy grief : Bool) := joy && !grief

def inPassage (p : Person) : Bool :=
  if p = «nadav» then decide ((words.drop 37).take 1 = ["נדב"]) else
  if p = «abihu» then decide ((words.drop 38).take 1 = ["ואביהוא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «nadav» = true ∧
     inPassage «abihu» = true ∧
     (words.drop 8).take 4 = ["אותו", "היום", "היתה", "שמחה"]) ∧
    (refutes true g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (j : Bool) :
    (inPassage «nadav» = true ∧
     inPassage «abihu» = true ∧
     (words.drop 35).take 4 = ["הא", "שכיב", "נדב", "ואביהוא"]) ∧
    (refutes j true = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.EighthDayJoyAndGrief
