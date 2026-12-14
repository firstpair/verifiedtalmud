import VerifiedTalmud.Catalog
/-! 51a:16–17. Code generalization and detail as zero and amplification and restriction as one. The flag marks this verse, where the school of Rabbi Yishmael teaches the other method. -/
namespace Talmud.RabbiTwoMethods
open Catalog

def paragraph16 : List String := ["ואמרינן", "במאי", "קא", "מיפלגי", "רבי", "דריש", "כללי", "ופרטי", "רבי", "יוסי", "ברבי", "יהודה", "דריש", "ריבויי", "ומיעוטי"]
def paragraph17 : List String := ["אין", "בעלמא", "רבי", "כללי", "ופרטי", "דריש", "והכא", "כדתנא", "דבי", "רבי", "ישמעאל"]

def words : List String := paragraph16 ++ paragraph17
abbrev method (isRabbi : Bool) : Nat := if isRabbi then 0 else 1
abbrev rabbiMethod (here : Bool) : Nat := if here then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["רבי", "דריש"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 9).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 11 = ["רבי", "דריש", "כללי", "ופרטי", "רבי", "יוסי", "ברבי", "יהודה", "דריש", "ריבויי", "ומיעוטי"]) ∧
    (method a = method b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 11 = ["אין", "בעלמא", "רבי", "כללי", "ופרטי", "דריש", "והכא", "כדתנא", "דבי", "רבי", "ישמעאל"]) ∧
    (rabbiMethod h = 1 ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RabbiTwoMethods
