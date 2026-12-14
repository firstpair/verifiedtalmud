import VerifiedTalmud.Catalog
/-! 23a:4–6. The flags mark Rabbi Yehuda’s view and that a dry offering was mixed with an oiled one. The first tanna permits it; Rabbi Yehuda forbids it. The flags mark an offering for bulls or rams and one for sheep. The two log per tenth for bulls and rams and three for sheep are the standard measures, assumed from the English; the offerings differ only when the kinds differ. -/
namespace Talmud.BullsLogAndSheepLog
open Catalog

def paragraph4 : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "חרב", "שנתערב", "בבלול", "יקריב", "רבי", "יהודה", "אומר", "לא", "יקריב", "מאי", "לאו", "קומץ", "דמנחת", "חוטא", "דאיערב", "בקומץ", "דמנחת", "נדבה"]
def paragraph5 : List String := ["לא", "מנחת", "פרים", "ואילים", "במנחת", "כבשים"]
def paragraph6 : List String := ["והא", "בהדיא", "קתני", "לה", "מנחת", "פרים", "ואילים", "במנחת", "כבשים", "וחרב", "שנתערב", "בבלול", "יקרב", "רבי", "יהודה", "אומר", "לא", "יקרב", "פירושי", "קמפרש", "לה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayOffer (yehudaView mixedDry : Bool) : Bool := !(yehudaView && mixedDry)
abbrev oilLog (bullOrRam : Bool) : Nat := if bullOrRam then 2 else 3
abbrev differentOil (a b : Bool) : Bool := decide (oilLog a ≠ oilLog b)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["יוחנן", "לריש", "לקיש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 3 = ["לריש", "לקיש", "חרב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 5 = ["רבי", "יהודה", "אומר", "לא", "יקריב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 4 = ["חרב", "שנתערב", "בבלול", "יקריב"]) ∧
    (mayOffer false m = true ∧ mayOffer true true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 5 = ["מנחת", "פרים", "ואילים", "במנחת", "כבשים"]) ∧
    (differentOil true false = true ∧ (differentOil a b = true ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BullsLogAndSheepLog
