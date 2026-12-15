import VerifiedTalmud.Catalog
/-! 168b:6. They request a second deed so that surrendering one leaves one. This describes the request without implying permission. Assume exactly one is taken and no further losses. -/
namespace Talmud.TheOwnersRequestInPumbedita
open Catalog

def words : List String := ["הנהו", "ערבאי", "דאתו", "לפומבדיתא", "דהוו", "קא", "אנסי", "ארעתא", "דאינשי", "אתו", "מרוותיהו", "לקמיה", "דאביי", "א\"ל", "ליחזי", "מר", "שטרי'", "ולכתוב", "לן", "מר", "שטרא", "אחרינא", "עליה", "דאי", "מיתניס", "חד", "נקיטינן", "חד", "בידן"]

abbrev stillHeld (copies lost : Nat) := copies - lost

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 6 = ["ולכתוב", "לן", "מר", "שטרא", "אחרינא", "עליה"] ∧
     (words.drop 23).take 6 = ["דאי", "מיתניס", "חד", "נקיטינן", "חד", "בידן"]) ∧
    (stillHeld 2 1 = 1 ∧ stillHeld 1 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 6 = ["דאי", "מיתניס", "חד", "נקיטינן", "חד", "בידן"]) ∧
    (0 < stillHeld n 1 ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold stillHeld; omega

end Talmud.TheOwnersRequestInPumbedita
