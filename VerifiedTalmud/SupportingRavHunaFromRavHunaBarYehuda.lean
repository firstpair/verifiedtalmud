import VerifiedTalmud.Catalog
/-! 46a:24. Rav Huna bar Yehuda raised the objection to support Rav Huna; the addressee, Rava, appears only in parentheses and is not named. The first flag says the objection was raised, the second that it was raised for Rav Huna; it supports him only then. -/
namespace Talmud.SupportingRavHunaFromRavHunaBarYehuda
open Catalog

def words : List String := ["מתיב", "רב", "הונא", "בר", "יהודה", "(לרבא)", "לסיועי", "לרב", "הונא"]

abbrev supports (objector target : Person) : Bool := decide (objector = «rav-huna-bar-yehuda») && decide (target = «rav-huna»)
abbrev objectionHelps (raised forTarget : Bool) : Bool := raised && forTarget

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רב", "הונא", "בר", "יהודה"]) ∧
    (supports «rav-huna-bar-yehuda» «rav-huna» = true ∧ supports «rav-huna» «rav-huna-bar-yehuda» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 6).take 3 = ["לסיועי", "לרב", "הונא"]) ∧
    (objectionHelps a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SupportingRavHunaFromRavHunaBarYehuda
