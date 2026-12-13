import VerifiedTalmud.Catalog
/-! 44a:15. In the report brought by Rav Dimi, the five words beginning with the blessing form a single block immediately before a two-word question. The application to the present case is left as a question in this paragraph. An observation that both subjects are named is compatible with a rule requiring both and one accepting either. The two tests disagree on each single subject. No general rule is inferred from the single precedent. -/
namespace Talmud.DimiAndTheNewMoonConclusion
open Catalog

def words : List String := ["מיחתם", "במאי", "חתים", "כי", "אתא", "רב", "דימי", "אמר", "רב", "חתים", "בר\"ח", "ברוך", "מקדש", "ישראל", "וראשי", "חדשים", "הכא", "מאי"]

def namesBoth (israel months : Bool) := israel && months

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 5).take 2 = ["רב", "דימי"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["רב", "חתים"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 8 = ["כי", "אתא", "רב", "דימי", "אמר", "רב", "חתים", "בר\"ח"] ∧
     (words.drop 11).take 5 = ["ברוך", "מקדש", "ישראל", "וראשי", "חדשים"] ∧
     (words.drop 16).take 2 = ["הכא", "מאי"]) ∧
    ((words.drop 11).take 5 ++ (words.drop 16).take 2 = words.drop 11 ∧ (words.drop 16).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 4 = ["מקדש", "ישראל", "וראשי", "חדשים"] ∧
     (words.drop 16).take 2 = ["הכא", "מאי"]) ∧
    (namesBoth true true = (true || true) ∧ ∀ x y, namesBoth x y ≠ (x || y) ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,by decide⟩

end Talmud.DimiAndTheNewMoonConclusion
