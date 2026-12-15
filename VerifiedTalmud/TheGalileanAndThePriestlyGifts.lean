import VerifiedTalmud.Catalog
/-! 13a:1–2. Model the aligned distinction between retaining an existing ownership interest and receiving a priestly portion. Assume an ordinary living offering of lesser sanctity for the first case. A priestly gift is received from the divine table in the reply. Compare with the ordinary case without deciding other sources of title. -/
namespace Talmud.TheGalileanAndThePriestlyGifts
open Catalog

def paragraph1 : List String := ["לישני", "הא", "רבי", "יוסי", "הגלילי", "הא", "רבנן"]
def paragraph2 : List String := ["(אמר", "ליה)", "מתנות", "כהונה", "קאמרת", "שאני", "מתנות", "כהונה", "דכי", "קא", "זכו", "משלחן", "גבוה", "קא", "זכו"]

def words : List String := paragraph1 ++ paragraph2
abbrev teacher := «rabbi-yose-hagelili»
abbrev retained (priorOwner priestlyGift : Bool) := priorOwner && !priestlyGift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 7 = ["לישני", "הא", "רבי", "יוסי", "הגלילי", "הא", "רבנן"] ∧
     (words.drop 12).take 3 = ["שאני", "מתנות", "כהונה"]) ∧
    (teacher = «rabbi-yose-hagelili» ∧ retained true false = true ∧ retained true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 15).take 7 = ["דכי", "קא", "זכו", "משלחן", "גבוה", "קא", "זכו"]) ∧
    (retained p false ≠ retained p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheGalileanAndThePriestlyGifts
