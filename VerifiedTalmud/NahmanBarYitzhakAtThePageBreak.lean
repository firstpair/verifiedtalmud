import VerifiedTalmud.Catalog
/-! 122b:22. The reporting verb is followed by Rav Naḥman bar Yitzḥak’s full name. The pair checks the catalog identity against this line’s remaining tokens. The two patronymic tokens end the paragraph. The edition’s reference to Reish Lakish supplies context outside this Hebrew fragment. -/
namespace Talmud.NahmanBarYitzhakAtThePageBreak
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק"]

abbrev speaker : Person × List String := («rav-nahman-b-yitzhak»,words.drop 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) ∧
    (words.head? = some "אמר" ∧ speaker = («rav-nahman-b-yitzhak»,["רב","נחמן","בר","יצחק"])) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 2 = ["בר", "יצחק"]) ∧
    (words.drop 3 = ["בר","יצחק"] ∧ words.drop 5 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahmanBarYitzhakAtThePageBreak
