import VerifiedTalmud.Catalog
/-! 52a:20. After the buyer takes possession, Hanilai bar Idi’s rule still lets the orphans undo the sale before payment. Model the available value in whole price units. The ordinary effect of taking possession holds the buyer to the sale price when the market falls. -/
namespace Talmud.PriceChangesAfterTakingOrphansProduce
open Catalog

def words : List String := ["משוך", "פירי", "מיתמי", "אייקור", "היינו", "דרב", "חנילאי", "בר", "אידי", "זול", "לא", "יהא", "כח", "הדיוט", "חמור", "מהקדש"]

abbrev protected115 (sale market : Nat) := if sale < market then market else sale

def inPassage (p : Person) : Bool :=
  if p = «rav-hanilai-b-idi» then decide ((words.drop 5).take 4 = ["דרב", "חנילאי", "בר", "אידי"]) else
  false

theorem textualCase (p m : Nat) :
    (inPassage «rav-hanilai-b-idi» = true ∧
     (words.drop 0).take 9 = ["משוך", "פירי", "מיתמי", "אייקור", "היינו", "דרב", "חנילאי", "בר", "אידי"]) ∧
    (p < m → protected115 p m = m) := by
  refine ⟨by decide, ?_⟩
  unfold protected115; split <;> omega

theorem consequence (p m : Nat) :
    (inPassage «rav-hanilai-b-idi» = true ∧
     (words.drop 9).take 7 = ["זול", "לא", "יהא", "כח", "הדיוט", "חמור", "מהקדש"]) ∧
    (m < p → protected115 p m = p ∧ m < protected115 p m) := by
  refine ⟨by decide, ?_⟩
  unfold protected115; split <;> omega

end Talmud.PriceChangesAfterTakingOrphansProduce
