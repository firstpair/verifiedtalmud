import VerifiedTalmud.Catalog
/-! 41b:10–11. The first flag marks intent to make a furrow, the second a furrow that forms anyway. Rabbi Shimon permits the act unless the furrow is intended; an unintended result does not count. Methods: 0 handing the garment to the launderer as it is (Rav Yehuda), 1 tying the strings in a bundle (Rav Ḥanina), 2 sewing them up (Ravina). Rav Yehuda did not fear that the launderer would swap the strings; the others guarded them. Rav Ḥanina is left unnamed because the catalog does not separate the Babylonian Rav Ḥanina. -/
namespace Talmud.FringesLaunderedBundledAndSewn
open Catalog

def paragraph10 : List String := ["דתניא", "רבי", "שמעון", "אומר", "גורר", "אדם", "מטה", "כסא", "וספסל", "ובלבד", "שלא", "יתכוין", "לעשות", "חריץ"]
def paragraph11 : List String := ["רב", "יהודה", "מסר", "ליה", "לקצרא", "רב", "חנינא", "עביד", "לה", "סיסא", "רבינא", "חייט", "להו", "מיחט"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayDrag (intendsFurrow furrowForms : Bool) : Bool := !intendsFurrow
abbrev guardsFringes (method : Nat) : Bool := decide (method ≥ 1 ∧ method ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 4 = ["רבי", "שמעון", "אומר", "גורר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 3 = ["רב", "יהודה", "מסר"]) else
  if p = «ravina-(i)» then decide ((words.drop 24).take 2 = ["רבינא", "חייט"]) else
  false

theorem textualCase (i f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 9).take 5 = ["ובלבד", "שלא", "יתכוין", "לעשות", "חריץ"]) ∧
    (mayDrag i f = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 19).take 9 = ["רב", "חנינא", "עביד", "לה", "סיסא", "רבינא", "חייט", "להו", "מיחט"]) ∧
    (guardsFringes 0 = false ∧ guardsFringes 1 = true ∧ guardsFringes 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FringesLaunderedBundledAndSewn
