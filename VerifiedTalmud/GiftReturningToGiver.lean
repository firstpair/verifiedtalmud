import VerifiedTalmud.Catalog
/-! 137b:7. Only when the gift is to pass afterwards to another person; the second flag marks that the remainder goes to another. רשב"ג in this dispute about a gift with a successor is taken as Rabban Shimon ben Gamliel (II). Then even Rabban Shimon ben Gamliel does not validate the sale, and the Rabbis never do. -/
namespace Talmud.GiftReturningToGiver
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "משום", "דאתו", "ממולאי", "אמריתו", "מילי", "מוליאתא", "אפילו", "רשב\"ג", "לא", "קאמר", "אלא", "לאחר", "אבל", "לעצמו", "לא"]

abbrev saleValid (rsgView toAnother : Bool) : Bool := rsgView && toAnother

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 2).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 2 = ["אפילו", "רשב\"ג"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 6 = ["אפילו", "רשב\"ג", "לא", "קאמר", "אלא", "לאחר"]) ∧
    (saleValid true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 3 = ["אבל", "לעצמו", "לא"]) ∧
    (saleValid r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GiftReturningToGiver
