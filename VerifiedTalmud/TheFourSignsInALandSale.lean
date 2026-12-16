import VerifiedTalmud.Catalog
/-! 53a:10. The preceding paragraph introduces Rabban Shimon ben Gamliel’s signs. Reeds identify a stream for the cited ritual case and a sycamore identifies a plain. The Gemara extends the transaction example to all four. Each listed plant identifies a unique terrain in this table. -/
namespace Talmud.TheFourSignsInALandSale
open Catalog

def words : List String := ["סימן", "לנחלים", "קנים", "נפקא", "מינה", "לנחל", "איתן", "סימן", "לשפלה", "שקמה", "נפקא", "מינה", "למקח", "וממכר", "השתא", "דאתית", "להכי", "כולהו", "נמי", "למקח", "וממכר:"]

abbrev signs782 := [("gallnut oak","mountains"), ("palm","valley"), ("reeds","stream"), ("sycamore","plain")]

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 3 = ["סימן", "לנחלים", "קנים"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 10 = ["סימן", "לנחלים", "קנים", "נפקא", "מינה", "לנחל", "איתן", "סימן", "לשפלה", "שקמה"]) ∧
    (signs782.drop 2 = [("reeds","stream"), ("sycamore","plain")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p a b : String) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 7 = ["השתא", "דאתית", "להכי", "כולהו", "נמי", "למקח", "וממכר:"]) ∧
    ((p,a) ∈ signs782 → (p,b) ∈ signs782 → a = b) := by
  refine ⟨by decide, ?_⟩
  simp [signs782] <;> grind

end Talmud.TheFourSignsInALandSale
