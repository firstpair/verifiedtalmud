import VerifiedTalmud.Catalog
/-! 43b:1–2. A limb is joined together, while a handful is loose grains, so one might not treat the handful as one unit. The flags mark a piggul handful and part of it already on the pyre. Once the fire took hold of part, he burns all of it ab initio; without the piggul status the ruling does not arise. -/
namespace Talmud.RavAhaiBurnsTheWholeHandful
open Catalog

def paragraph1 : List String := ["אבר", "דמחבר", "אבל", "קומץ", "דמיפרת", "אימא", "לא", "קמ\"ל"]
def paragraph2 : List String := ["אמר", "רב", "אחאי", "הלכך", "האי", "קומץ", "פיגול", "דפלגיה", "מחית", "אארעא", "ופלגיה", "אסקיה", "המערכה", "ומשלה", "בו", "האור", "מסיקנא", "ליה", "לכוליה", "לכתחלה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev burnAll (piggul partlyOnAltar : Bool) : Bool := piggul && partlyOnAltar

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 9).take 2 = ["רב", "אחאי"]) else
  false

theorem textualCase  :
    (inPassage «rav-achai» = true ∧
     (words.drop 0).take 5 = ["אבר", "דמחבר", "אבל", "קומץ", "דמיפרת"]) ∧
    (burnAll true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-achai» = true ∧
     (words.drop 24).take 3 = ["מסיקנא", "ליה", "לכוליה"]) ∧
    (burnAll false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavAhaiBurnsTheWholeHandful
