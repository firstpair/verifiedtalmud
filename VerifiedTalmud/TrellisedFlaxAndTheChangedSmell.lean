import VerifiedTalmud.Catalog
/-! 17a:20. If trellising alone made a changed product, flax over a shrub would count as changed; the model requires a changed smell as well. The first flag marks trellising, the second a changed smell. The vine’s smell changes and the flax’s does not. -/
namespace Talmud.TrellisedFlaxAndTheChangedSmell
open Catalog

def words : List String := ["מתקיף", "לה", "רבינא", "הדלה", "פשתן", "על", "גבי", "היגא", "ה\"נ", "דלישתני", "א\"כ", "לא", "מצית", "אמרת", "מה", "פשתן", "שלא", "נשתנה", "דהא", "פשתן", "נמי", "משתני", "א\"ל", "זה", "נשתנה", "ריחו", "וזה", "לא", "נשתנה", "ריחו:"]

abbrev changedProduct (trellised smellChanged : Bool) : Bool := trellised && smellChanged

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 5 = ["הדלה", "פשתן", "על", "גבי", "היגא"]) ∧
    (changedProduct true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 6 = ["זה", "נשתנה", "ריחו", "וזה", "לא", "נשתנה"]) ∧
    (changedProduct true true = true ∧ changedProduct t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TrellisedFlaxAndTheChangedSmell
