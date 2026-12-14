import VerifiedTalmud.Catalog
/-! 47b:12. The first flag marks objects owned by a gentile, the second Rabbi Yoḥanan’s view. On that view they acquire residence like any owned objects. The first flag marks a gentile owner, the second the risk of confusing him with a Jewish owner. The rule is a decree on that account. -/
namespace Talmud.GentilesObjectsAndShabbatResidence
open Catalog

def words : List String := ["ורב", "חייא", "בר", "אבין", "אמר", "רבי", "יוחנן", "חפצי", "נכרי", "קונין", "שביתה", "גזירה", "בעלים", "דנכרי", "אטו", "בעלים", "דישראל"]

abbrev acquiresResidence (gentileOwned yochananView : Bool) : Bool := !gentileOwned || yochananView
abbrev decreeApplies (gentileOwner mightConfuse : Bool) : Bool := gentileOwner && mightConfuse

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 0).take 4 = ["ורב", "חייא", "בר", "אבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["חפצי", "נכרי", "קונין", "שביתה"]) ∧
    (acquiresResidence true true = true ∧ acquiresResidence false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["גזירה", "בעלים", "דנכרי", "אטו", "בעלים", "דישראל"]) ∧
    (decreeApplies true true = true ∧ decreeApplies false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GentilesObjectsAndShabbatResidence
