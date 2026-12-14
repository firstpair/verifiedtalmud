import VerifiedTalmud.Catalog
/-! 19b:24–25. The flags say a tree, a fence, or a barrier of reeds less than three handbreadths apart stands at the corner. The question is whether the reed barrier alone suffices; the model records the answer of the baraita that follows. Any one of a tree, a fence or a barrier of reeds serves as a double post; with none of them there is no double post. The Gemara goes on to question whether the baraita refers to reeds less than three apart. -/
namespace Talmud.ReedBarrierAsDoublePost
open Catalog

def paragraph24 : List String := ["בעא", "מיניה", "אביי", "מרבה", "חיצת", "הקנים", "קנה", "קנה", "פחות", "משלשה", "נידון", "משום", "דיומד", "או", "לאו"]
def paragraph25 : List String := ["אמר", "ליה", "תניתוה", "היה", "שם", "אילן", "או", "גדר", "או", "חיצת", "הקנים", "נידון", "משום", "דיומד", "מאי", "לאו", "קנה", "קנה", "פחות", "משלשה"]

def words : List String := paragraph24 ++ paragraph25
abbrev servesAsPost (tree fence reeds : Bool) : Bool := tree || fence || reeds

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["בעא", "מיניה", "אביי", "מרבה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 3 = ["מרבה", "חיצת", "הקנים"]) else
  false

theorem textualCase (t g : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 12 = ["מרבה", "חיצת", "הקנים", "קנה", "קנה", "פחות", "משלשה", "נידון", "משום", "דיומד", "או", "לאו"]) ∧
    (servesAsPost t g true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

theorem consequence (g r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 18).take 11 = ["היה", "שם", "אילן", "או", "גדר", "או", "חיצת", "הקנים", "נידון", "משום", "דיומד"]) ∧
    (servesAsPost true g r = true ∧ servesAsPost false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.ReedBarrierAsDoublePost
