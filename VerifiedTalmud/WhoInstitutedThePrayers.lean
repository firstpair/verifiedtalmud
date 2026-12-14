import VerifiedTalmud.Catalog
/-! 26b:4. View 1 is that the patriarchs instituted the prayers; view 2 is that they were instituted to match the daily offerings. He holds view 2, the daily offerings, against view 1. -/
namespace Talmud.WhoInstitutedThePrayers
open Catalog

def words : List String := ["איתמר", "רבי", "יוסי", "ברבי", "חנינא", "אמר", "תפלות", "אבות", "תקנום", "רבי", "יהושע", "בן", "לוי", "אמר", "תפלות", "כנגד", "תמידין", "תקנום"]

def view (p : Person) : Nat := if p = «rabbi-yose-b-chanina» then 1 else if p = «rabbi-yehoshua-b-levi» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 5 = ["רבי", "יוסי", "ברבי", "חנינא", "אמר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 9).take 5 = ["רבי", "יהושע", "בן", "לוי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 1).take 8 = ["רבי", "יוסי", "ברבי", "חנינא", "אמר", "תפלות", "אבות", "תקנום"]) ∧
    (view «rabbi-yose-b-chanina» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 9 = ["רבי", "יהושע", "בן", "לוי", "אמר", "תפלות", "כנגד", "תמידין", "תקנום"]) ∧
    (view «rabbi-yehoshua-b-levi» = 2 ∧ view «rabbi-yose-b-chanina» ≠ view «rabbi-yehoshua-b-levi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoInstitutedThePrayers
