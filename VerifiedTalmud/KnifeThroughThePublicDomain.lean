import VerifiedTalmud.Catalog
/-! 7b:1–2. The first flag marks a life that may exist, the second an act needed to save it. Rabba says it teaches that one may bring a knife through the public domain for the fetus. The mishna clears the rubble even if it is uncertain whether the person is alive; where no life may be at stake, nothing is permitted. -/
namespace Talmud.KnifeThroughThePublicDomain
open Catalog

def paragraph1 : List String := ["מחתך", "בבשר", "הוא", "אמר", "רבה", "לא", "נצרכה", "להביא", "סכין", "דרך", "רשות", "הרבים"]
def paragraph2 : List String := ["ומאי", "קמשמע", "לן", "דמספיקא", "מחללינן", "שבתא", "תנינא", "מי", "שנפלה", "עליו", "מפולת", "ספק", "הוא", "שם", "ספק", "אינו", "שם", "ספק", "חי", "ספק", "מת", "ספק", "כנעני", "ספק", "ישראל", "מפקחין", "עליו", "את", "הגל"]

def words : List String := paragraph1 ++ paragraph2
abbrev desecrate (maybeAlive needed : Bool) : Bool := maybeAlive && needed

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 5 = ["להביא", "סכין", "דרך", "רשות", "הרבים"]) ∧
    (desecrate true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 29).take 4 = ["ספק", "חי", "ספק", "מת"]) ∧
    (desecrate false n = false ∧ desecrate true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.KnifeThroughThePublicDomain
