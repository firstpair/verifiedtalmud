import VerifiedTalmud.Catalog
/-! 100b:4–5. The flags mark a sale by the court and that it was announced. Without announcement the court erred in a mishna and the sale is reversed. Rav Yosef is taken as Rav Yosef bar Ḥiyya. The flag marks consecrated property. Orphans’ property is announced thirty days, consecrated property sixty. -/
namespace Talmud.CourtSaleWithoutAnnouncement
open Catalog

def paragraph4 : List String := ["אמר", "אמימר", "משמיה", "דרב", "יוסף", "ב\"ד", "שמכרו", "בלא", "הכרזה", "נעשו", "כמי", "שטעו", "בדבר", "משנה", "וחוזרין"]
def paragraph5 : List String := ["נעשו", "ודאי", "טעו", "דתנן", "שום", "היתומין", "שלשים", "יום", "ושום", "ההקדש", "ששים", "יום", "ומכריזין", "בבקר", "ובערב"]

def words : List String := paragraph4 ++ paragraph5
abbrev saleVoid (courtSale announced : Bool) : Bool := courtSale && !announced
abbrev announceDays (consecrated : Bool) : Nat := if consecrated then 60 else 30

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 3 = ["אמר", "אמימר", "משמיה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["משמיה", "דרב", "יוסף"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 4 = ["שמכרו", "בלא", "הכרזה", "נעשו"]) ∧
    (saleVoid true false = true ∧ saleVoid c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «amemar» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 19).take 8 = ["שום", "היתומין", "שלשים", "יום", "ושום", "ההקדש", "ששים", "יום"]) ∧
    (announceDays false = 30 ∧ announceDays true = 60 ∧ announceDays true = 2 * announceDays false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtSaleWithoutAnnouncement
