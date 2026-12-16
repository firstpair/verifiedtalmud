import VerifiedTalmud.Catalog
/-! 108b:13. The aligned exchange identifies Noah as the speaker. A temporary prohibition on the ark extends even to the usually permitted relationship. An independently prohibited relationship remains excluded even without the temporary restriction. -/
namespace Talmud.NoahsReplyToTheRaven
open Catalog

def words : List String := ["אמר", "לו", "רשע", "במותר", "לי", "נאסר", "לי", "בנאסר", "לי", "לא", "כ\"ש"]

abbrev barred468 (usualBan temporaryBan : Bool) := usualBan || temporaryBan

def inPassage (p : Person) : Bool :=
  if p = «noah» then decide ((words.drop 0).take 2 = ["אמר", "לו"]) else
  false

theorem textualCase  :
    (inPassage «noah» = true ∧
     (words.drop 0).take 7 = ["אמר", "לו", "רשע", "במותר", "לי", "נאסר", "לי"]) ∧
    (barred468 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «noah» = true ∧
     (words.drop 7).take 4 = ["בנאסר", "לי", "לא", "כ\"ש"]) ∧
    (barred468 true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NoahsReplyToTheRaven
