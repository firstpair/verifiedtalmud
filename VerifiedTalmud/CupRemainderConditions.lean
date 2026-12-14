import VerifiedTalmud.Catalog
/-! 57b:6–7. The flag records that the blood could still have been applied if he wished. The flag records an active rejection. Without it the opposing view does not apply. -/
namespace Talmud.CupRemainderConditions
open Catalog

def paragraph6 : List String := ["אמר", "רב", "פפא", "אפילו", "למאן", "דאמר", "כוס", "אחד", "עושה", "חבירו", "שירים", "הני", "מילי", "היכא", "דאי", "בעי", "למיתב", "מצי", "יהיב", "אבל", "האי", "דאי", "בעי", "למיתב", "לא", "מצי", "יהיב", "לא"]
def paragraph7 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "אדרבה", "אפילו", "למאן", "דאמר", "כוס", "אחד", "עושה", "חבירו", "דחוי", "הני", "מילי", "דדחייה", "בידים", "אבל", "היכא", "דלא", "דחייה", "בידים", "לא"]

def words : List String := paragraph6 ++ paragraph7
abbrev remainder (couldApply : Bool) := couldApply
abbrev rejected (byHand : Bool) := byHand

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 31).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 13).take 6 = ["היכא", "דאי", "בעי", "למיתב", "מצי", "יהיב"]) ∧
    (remainder c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 46).take 4 = ["הני", "מילי", "דדחייה", "בידים"]) ∧
    (rejected h = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CupRemainderConditions
