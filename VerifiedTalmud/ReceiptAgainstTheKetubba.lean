import VerifiedTalmud.Catalog
/-! 54b:7. A maneh is one hundred zuz. A virgin’s document of two hundred with a receipt for a maneh leaves one hundred; a widow’s maneh with a receipt for fifty leaves fifty. Any reduction below two hundred for a virgin or a maneh for a widow makes the marriage promiscuous. -/
namespace Talmud.ReceiptAgainstTheKetubba
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "אם", "רצה", "כותב", "לבתולה", "שטר", "של", "מאתים", "והיא", "כותבת", "התקבלתי", "ממך", "מנה", "ולאלמנה", "מנה", "והיא", "כותבת", "התקבלתי", "ממך", "חמשים", "זוז", "רבי", "מאיר", "אומר", "כל", "הפוחת", "לבתולה", "ממאתים", "ולאלמנה", "ממנה", "הרי", "זו", "בעילת", "זנות:"]

abbrev effective (written received : Nat) : Nat := written - received
abbrev meirForbids (actual minimum : Nat) : Bool := decide (actual < minimum)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 5 = ["רבי", "יהודה", "אומר", "אם", "רצה"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 5 = ["רבי", "מאיר", "אומר", "כל", "הפוחת"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 8 = ["שטר", "של", "מאתים", "והיא", "כותבת", "התקבלתי", "ממך", "מנה"]) ∧
    (effective 200 100 = 100 ∧ effective 100 50 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 6 = ["כל", "הפוחת", "לבתולה", "ממאתים", "ולאלמנה", "ממנה"]) ∧
    (meirForbids (effective 200 100) 200 = true ∧ meirForbids 200 200 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReceiptAgainstTheKetubba
