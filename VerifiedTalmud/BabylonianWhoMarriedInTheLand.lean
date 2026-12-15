import VerifiedTalmud.Catalog
/-! 44b:8–10. The first flag marks a Babylonian who married in the Land and received her slaves, the second that he intends to return. The question is whether he may take them out of the Land. Since the law is with her, they may be like hers; or, since their produce is pledged to him, like his. -/
namespace Talmud.BabylonianWhoMarriedInTheLand
open Catalog

def paragraph8 : List String := ["בעי", "רבי", "ירמיה", "בן", "בבל", "שנשא", "אשה", "בארץ", "ישראל", "והכניסה", "לו", "עבדים", "ושפחות", "ודעתו", "לחזור", "מהו"]
def paragraph9 : List String := ["תיבעי", "למ\"ד", "הדין", "עמה", "תיבעי", "למ\"ד", "הדין", "עמו"]
def paragraph10 : List String := ["תיבעי", "למאן", "דאמר", "הדין", "עמה", "כיון", "דהדין", "עמה", "כדידה", "דמו", "או", "דילמא", "כיון", "דמשעבדי", "ליה", "לפירא", "כדידיה", "דמו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev dilemma (babylonian meansToReturn : Bool) : Bool := babylonian && meansToReturn
abbrev treatedAsHers (lawWithHer fruitPledged : Bool) : Bool := lawWithHer && !fruitPledged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  false

theorem textualCase (b r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 12 = ["בן", "בבל", "שנשא", "אשה", "בארץ", "ישראל", "והכניסה", "לו", "עבדים", "ושפחות", "ודעתו", "לחזור"]) ∧
    (dilemma b r = true ↔ b = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 29).take 5 = ["כיון", "דהדין", "עמה", "כדידה", "דמו"]) ∧
    (treatedAsHers true false = true ∧ treatedAsHers true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabylonianWhoMarriedInTheLand
