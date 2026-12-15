import VerifiedTalmud.Catalog
/-! 13b:17. A betrothed man and his pregnant betrothed came before Rav Yosef. The first flag is that she says the child is his; the second that he agrees. She said the child was from him, and he answered in turn; paternity is settled only when both agree. The first flag is that she says the child is his; the second that he agrees. -/
namespace Talmud.BetrothedPairBeforeRavYosef
open Catalog

def words : List String := ["ההוא", "ארוס", "וארוסתו", "דאתו", "לקמיה", "דרב", "יוסף", "היא", "אמרה", "מיניה", "והוא", "אמר"]

abbrev paternityClear (sheSaysHim heAgrees : Bool) : Bool := sheSaysHim && heAgrees

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 7 = ["ההוא", "ארוס", "וארוסתו", "דאתו", "לקמיה", "דרב", "יוסף"]) ∧
    (paternityClear true true = true ∧ paternityClear s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 5 = ["היא", "אמרה", "מיניה", "והוא", "אמר"]) ∧
    (paternityClear false h = false ∧ paternityClear true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BetrothedPairBeforeRavYosef
