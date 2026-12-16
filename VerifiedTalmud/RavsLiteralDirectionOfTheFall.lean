import VerifiedTalmud.Catalog
/-! 52b:15. Both glosses end with the same emphatic word. The direction terms remain distinct. Hold fixed the mishnah’s fall caused by the sound of digging. True means forward, false backward. Apply its two outcomes under Rav’s literal reading. -/
namespace Talmud.RavsLiteralDirectionOfTheFall
open Catalog

def words : List String := ["נפל", "לפניו", "כו':", "אמר", "רב", "לפניו", "לפניו", "ממש", "לאחריו", "אחריו", "ממש"]

abbrev front132 := (words.drop 6).take 2
abbrev back132 := words.drop 9
abbrev liable132 (front : Bool) := if front then true else false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 3).take 5 = ["אמר", "רב", "לפניו", "לפניו", "ממש"] ∧
     (words.drop 8).take 3 = ["לאחריו", "אחריו", "ממש"]) ∧
    (front132 = ["לפניו","ממש"] ∧ back132 = ["אחריו","ממש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["לפניו", "לפניו", "ממש", "לאחריו", "אחריו", "ממש"]) ∧
    (liable132 (!f) ≠ liable132 f ∧ liable132 true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavsLiteralDirectionOfTheFall
