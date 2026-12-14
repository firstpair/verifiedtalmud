import VerifiedTalmud.Catalog
/-! 20a:10. Rav Avdimi bar Hamduri glosses them as marzovelei, which Rabbi Abba explains as dung baskets (meaning 2); 1 stands for actual mats. The first flag marks the literal view; the second the chain of glosses. Rav Avdimi bar Hamduri has no catalog entry. He says they are actual mats. -/
namespace Talmud.WhatAreHotzalot
open Catalog

def words : List String := ["מאי", "חוצלות", "אמר", "רב", "אבדימי", "בר", "המדורי", "מרזובלי", "מאי", "מרזובלי", "אמר", "ר'", "אבא", "מזבלי", "ר'", "שמעון", "בן", "לקיש", "אומר", "מחצלות", "ממש"]

abbrev meaning (literalView glossChain : Bool) : Nat := if literalView then 1 else if glossChain then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 10).take 3 = ["אמר", "ר'", "אבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 5 = ["ר'", "שמעון", "בן", "לקיש", "אומר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 7 = ["מרזובלי", "מאי", "מרזובלי", "אמר", "ר'", "אבא", "מזבלי"]) ∧
    (meaning false g = (if g then 2 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 7 = ["ר'", "שמעון", "בן", "לקיש", "אומר", "מחצלות", "ממש"]) ∧
    (meaning true g = 1) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WhatAreHotzalot
