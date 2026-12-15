import VerifiedTalmud.Catalog
/-! 23b:1–5. After the preceding attribution to Rabbi, treat the next challenge separately. Assume the replacement was sacrificed before recovery. Give two extensions agreeing on the stated case but diverging when further circumstances can matter. -/
namespace Talmud.WhatAnUnqualifiedOfferingRuleLeavesOpen
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "אפי'", "רבנן", "לא", "רבי", "היא"]
def paragraph2 : List String := ["תנן", "המפריש", "חטאת", "ואבדה", "והקריב", "אחרת", "תחתיה", "תמות"]
def paragraph3 : List String := ["טעמא", "דקריבה", "הא", "לא", "הקריבה", "תרעה", "ל\"ש", "מתכפר", "באבודה", "לא", "שנא", "מתכפר", "בשאינה", "אבודה", "לא", "שנא", "משך", "ולא", "שנא", "לא", "משך"]
def paragraph4 : List String := ["תיובתא", "דתרוייהו"]
def paragraph5 : List String := ["מילתא", "דפסיקא", "ליה", "קתני", "מילתא", "דלא", "פסיקא", "ליה", "לא", "קתני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev dies (replacementOffered otherGround : Bool) := replacementOffered || otherGround

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 1 = ["רבי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["מאי", "לאו", "אפי'", "רבנן", "לא", "רבי", "היא"] ∧
     (words.drop 8).take 7 = ["המפריש", "חטאת", "ואבדה", "והקריב", "אחרת", "תחתיה", "תמות"]) ∧
    (dies true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 6 = ["טעמא", "דקריבה", "הא", "לא", "הקריבה", "תרעה"] ∧
     (words.drop 36).take 2 = ["תיובתא", "דתרוייהו"] ∧
     (words.drop 38).take 10 = ["מילתא", "דפסיקא", "ליה", "קתני", "מילתא", "דלא", "פסיקא", "ליה", "לא", "קתני"]) ∧
    (dies true true = dies true false ∧ dies false true ≠ dies false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatAnUnqualifiedOfferingRuleLeavesOpen
