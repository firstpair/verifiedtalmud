import VerifiedTalmud.Catalog
/-! 33b:7. The first flag marks the reading that the verse speaks of an intentional blow, absolved of the death penalty; the second marks that an unwitting blow is also a possible reading. The proof that one who injures pays and is not flogged works only on the intentional reading with no alternative. Plain Rav Mari is taken as rav-mari-b-rachel, the catalog’s only entry for רב מרי. The flags are as before. Rav Mari suggests the verse may speak of an unwitting blow, absolved of exile, where there is no forewarning; once that reading is possible the proof fails, and the Gemara concludes that it is difficult. -/
namespace Talmud.RavMariAbsolvedOfExile
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "מרי", "ממאי", "דבמזיד", "ונקה", "מקטלא", "דלמא", "בשוגג", "ונקה", "מגלות", "קשיא:"]

abbrev provesPaymentOnly (intentionalReading unwittingPossible : Bool) : Bool := intentionalReading && !unwittingPossible

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 2).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 0).take 8 = ["מתקיף", "לה", "רב", "מרי", "ממאי", "דבמזיד", "ונקה", "מקטלא"]) ∧
    (provesPaymentOnly true u = !u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 8).take 4 = ["דלמא", "בשוגג", "ונקה", "מגלות"]) ∧
    (provesPaymentOnly r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavMariAbsolvedOfExile
