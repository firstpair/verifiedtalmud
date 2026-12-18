import VerifiedTalmud.Catalog
/-! 27a:2. A bird needs one organ cut, an animal two. Two. -/
namespace Talmud.BirdAndBeastSlaughter
open Catalog

def words : List String := ["גמ׳", "השוחט", "דיעבד", "אין", "לכתחלה", "לא", "שנים", "בבהמה", "לכתחלה", "לא", "עד", "כמה", "לשחוט", "וליזיל", "איבעית", "אימא", "אאחד", "בעוף", "ואיבעית", "אימא", "ארובו", "של", "אחד", "כמוהו"]

abbrev valid2423 (bird : Bool) (organs : Nat) : Bool := if bird then organs ≥ 1 else organs ≥ 2

theorem textualCase  :
    ((words.drop 1).take 5 = ["השוחט", "דיעבד", "אין", "לכתחלה", "לא"]) ∧
    (valid2423 true 1 = true ∧ valid2423 false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["שנים", "בבהמה"]) ∧
    (valid2423 false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdAndBeastSlaughter
