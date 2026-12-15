import VerifiedTalmud.Catalog
/-! 20b:8–9. Like a weasel hidden in the foundations of houses: the knife is covered. The first flag marks a hidden knife, the second one left in view; only a hidden knife disqualifies. By Ze’eiri’s rule a broken neck with most flesh cut makes a carcass. Pinching does just that, so the priest would be pinching a dead bird. The flags mark the broken neck and the cut flesh. -/
namespace Talmud.ConcealedLikeAWeaselRavaOnPinching
open Catalog

def paragraph8 : List String := ["מ\"ד", "מפני", "שהוא", "מחליד", "מ\"ט", "לא", "אמר", "מפני", "שהוא", "דורס", "קסבר", "מוליך", "ומביא", "במליקה", "כשר", "ומ\"ד", "מפני", "שהוא", "דורס", "מאי", "טעמא", "לא", "אמר", "מפני", "שהוא", "מחליד", "אמר", "לך", "חלדה", "היכי", "דמי", "כחולדה", "הדרה", "בעיקרי", "בתים", "דמכסיא", "הכא", "הא", "מיגליא"]
def paragraph9 : List String := ["אמר", "רבא", "אי", "קשיא", "לי", "הא", "קשיא", "לי", "וכי", "מתה", "עומד", "ומולק"]

def words : List String := paragraph8 ++ paragraph9
abbrev concealedInvalid (hidden exposed : Bool) : Bool := hidden && !exposed
abbrev carcass (neckBroken mostFleshCut : Bool) : Bool := neckBroken && mostFleshCut

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 40).take 1 = ["רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 7 = ["חלדה", "היכי", "דמי", "כחולדה", "הדרה", "בעיקרי", "בתים"]) ∧
    (concealedInvalid true false = true ∧ concealedInvalid h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 47).take 4 = ["וכי", "מתה", "עומד", "ומולק"]) ∧
    (carcass true true = true ∧ carcass n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ConcealedLikeAWeaselRavaOnPinching
