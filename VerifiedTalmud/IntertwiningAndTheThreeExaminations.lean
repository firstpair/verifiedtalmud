import VerifiedTalmud.Catalog
/-! 61a:7–8. In Rabbi Ami’s account, intertwining removes the distinction between near and far. Expand the abbreviated mishna from the aligned explanation. With one or two cleared, assign the status to the remainder. With all cleared, the unresolved source returns the status to all three. -/
namespace Talmud.IntertwiningAndTheThreeExaminations
open Catalog

def paragraph7 : List String := ["גמ׳", "מאי", "שנא", "רישא", "דלא", "מפליג", "ומאי", "שנא", "סיפא", "דקמפליג", "אמר", "רבי", "אמי", "במשולבות"]
def paragraph8 : List String := ["בדקה", "אחת", "[וכו']", "למה", "ליה", "למתני", "למה", "זה", "דומה"]

def words : List String := paragraph7 ++ paragraph8
abbrev possible1316 (intertwined nearby : Bool) := intertwined || nearby
abbrev affected1316 (cleared : Nat) := if cleared = 3 then 3 else 3 - cleared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 12).take 1 = ["אמי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 1).take 5 = ["מאי", "שנא", "רישא", "דלא", "מפליג"] ∧
     (words.drop 10).take 4 = ["אמר", "רבי", "אמי", "במשולבות"]) ∧
    (possible1316 t true = possible1316 t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 14).take 9 = ["בדקה", "אחת", "[וכו']", "למה", "ליה", "למתני", "למה", "זה", "דומה"]) ∧
    (affected1316 1 = 2 ∧ affected1316 2 = 1 ∧ affected1316 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntertwiningAndTheThreeExaminations
