import VerifiedTalmud.Catalog
/-! 39a:9–10. In Rabbi Yehuda’s two alternatives exactly one day is ordinary. Record separation on that day, with the first coordinate for day one. Represent the argument that one day is ordinary. Compare with treating both as festival days without claiming that the Sages accept his premise. -/
namespace Talmud.AConditionalBasketOnTwoDays
open Catalog

def paragraph9 : List String := ["ועוד", "אמר", "ר'", "יהודה", "מתנה", "אדם", "על", "הכלכלה", "ביו\"ט", "ראשון", "ואוכלה", "בשני"]
def paragraph10 : List String := ["וכן", "ביצה", "שנולדה", "בראשון", "תאכל", "בשני", "ולא", "הודו", "לו", "חכמים"]

def words : List String := paragraph9 ++ paragraph10
abbrev weekdayActs (festivalFirst : Bool) := (!festivalFirst,festivalFirst)
abbrev eggAllowed (first second : Bool) := !first || !second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["ועוד", "אמר", "ר'", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 8 = ["מתנה", "אדם", "על", "הכלכלה", "ביו\"ט", "ראשון", "ואוכלה", "בשני"]) ∧
    ((weekdayActs f).1 ≠ (weekdayActs f).2 ∧ (weekdayActs f).1 = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 10 = ["וכן", "ביצה", "שנולדה", "בראשון", "תאכל", "בשני", "ולא", "הודו", "לו", "חכמים"]) ∧
    (eggAllowed f (!f) = true ∧ eggAllowed true true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AConditionalBasketOnTwoDays
