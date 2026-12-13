import VerifiedTalmud.Catalog
/-! 38b:13. Count each proposed reply only against its own concern. Closing this list then requires spoilage on mixing, edibility raw and impairment of taste together. In this model the raw-edibility answer changes the combined result only when both other objections have already been answered. -/
namespace Talmud.SafraAndTheThreeObjectionsToOil
open Catalog

def words : List String := ["אמר", "רב", "ששת", "האי", "מישחא", "שליקא", "דארמאי", "אסור", "אמר", "רב", "ספרא", "למאי", "ניחוש", "לה", "אי", "משום", "איערובי", "מיסרא", "סרי", "אי", "משום", "בישולי", "עובדי", "כוכבים", "נאכל", "הוא", "כמו", "שהוא", "חי", "אי", "משום", "גיעולי", "עובדי", "כוכבים", "נותן", "טעם", "לפגם", "הוא", "ומותר"]

def unanswered (spoils raw impairs : Bool) := !spoils || !raw || !impairs

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rav-safra» then decide ((words.drop 9).take 2 = ["רב", "ספרא"]) else
  false

theorem textualCase (s r i : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 14).take 5 = ["אי", "משום", "איערובי", "מיסרא", "סרי"] ∧
     (words.drop 24).take 5 = ["נאכל", "הוא", "כמו", "שהוא", "חי"] ∧
     (words.drop 34).take 5 = ["נותן", "טעם", "לפגם", "הוא", "ומותר"]) ∧
    (unanswered s r i = false ↔ s = true ∧ r = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> cases i <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 19).take 5 = ["אי", "משום", "בישולי", "עובדי", "כוכבים"] ∧
     (words.drop 29).take 5 = ["אי", "משום", "גיעולי", "עובדי", "כוכבים"]) ∧
    (unanswered s true i ≠ unanswered s false i ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.SafraAndTheThreeObjectionsToOil
