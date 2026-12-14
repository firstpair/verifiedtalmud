import VerifiedTalmud.Catalog
/-! 33a:2–3. The input counts the judges; the flag takes Rav Naḥman’s view. The double “so-and-so” in the formula does not limit the court to two. Witnesses are two, so judges are two as well. -/
namespace Talmud.TwoJudgesOrThree
open Catalog

def paragraph2 : List String := ["ורב", "ששת", "אטו", "תנא", "כי", "רוכלא", "ליחשיב", "וליזיל"]
def paragraph3 : List String := ["אמר", "רב", "נחמן", "מנא", "אמינא", "לה", "דתנן", "הדיינים", "חותמין", "למטה", "או", "העדים", "מאי", "לאו", "דיינים", "דומיא", "דעדים", "מה", "עדים", "שנים", "אף", "דיינים", "נמי", "שנים", "ורב", "ששת", "מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]

def words : List String := paragraph2 ++ paragraph3
def courtSize (nahmanView : Bool) : Nat := if nahmanView then 2 else 3
abbrev validCourt (judges : Nat) (nahmanView : Bool) : Bool := decide (courtSize nahmanView ≤ judges)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["ורב", "ששת"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 6 = ["אטו", "תנא", "כי", "רוכלא", "ליחשיב", "וליזיל"]) ∧
    (validCourt 2 false = false ∧ validCourt 3 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w j : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 25).take 7 = ["מה", "עדים", "שנים", "אף", "דיינים", "נמי", "שנים"]) ∧
    (w = 2 → j = w → j = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoJudgesOrThree
