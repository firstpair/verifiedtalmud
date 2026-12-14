import VerifiedTalmud.Catalog
/-! 6b:16. The first flag marks a loan with a document, the second the three days before the festival. A documented loan may not be collected then, since it is secure and the payment would gladden him; at other times it may. With the flags as above: an oral loan is collected even in those days, because it is like rescuing the money from them. -/
namespace Talmud.CollectingFromGentilesBeforeTheirFestival
open Catalog

def words : List String := ["מתניתין", "דלא", "כר'", "יהושע", "בן", "קרחה", "דתניא", "ריב\"ק", "אומר", "מלוה", "בשטר", "אין", "נפרעין", "מהן", "מלוה", "על", "פה", "נפרעין", "מהן", "מפני", "שהוא", "כמציל", "מידם"]

abbrev mayCollect (written festivalDays : Bool) := !festivalDays || !written

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 2).take 4 = ["כר'", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 9).take 5 = ["מלוה", "בשטר", "אין", "נפרעין", "מהן"]) ∧
    (mayCollect true true = false ∧ mayCollect true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 19).take 4 = ["מפני", "שהוא", "כמציל", "מידם"]) ∧
    (mayCollect false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CollectingFromGentilesBeforeTheirFestival
