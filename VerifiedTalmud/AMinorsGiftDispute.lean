import VerifiedTalmud.Catalog
/-! 59a:19. The flags mark Rav Yeimar’s view and that the giver is a minor. On his view a minor’s gift is void. On his view the minor’s gift stands. -/
namespace Talmud.AMinorsGiftDispute
open Catalog

def words : List String := ["בעי", "אביי", "מתנתו", "מאי", "רב", "יימר", "אמר", "אין", "מתנתו", "מתנה", "מר", "בר", "רב", "אשי", "אמר", "מתנתו", "מתנה"]

abbrev giftValid (yeimarView minor : Bool) : Bool := !(yeimarView && minor)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["בעי", "אביי"]) else
  if p = «rav-yeimar» then decide ((words.drop 4).take 2 = ["רב", "יימר"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 10).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 4).take 6 = ["רב", "יימר", "אמר", "אין", "מתנתו", "מתנה"]) ∧
    (giftValid true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 10).take 7 = ["מר", "בר", "רב", "אשי", "אמר", "מתנתו", "מתנה"]) ∧
    (giftValid false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AMinorsGiftDispute
