import VerifiedTalmud.Catalog
/-! 30b:5. Rav Yehuda citing Rav: if one concealed the knife between one siman and the other and cut, the slaughter is invalid. Location 0 is between the simanim, 1 under the hide. If the knife was concealed under the hide, the slaughter is valid (location 1). -/
namespace Talmud.KnifeHiddenBetweenSimanim
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "החליד", "את", "הסכין", "בין", "סימן", "לסימן", "ופסקו", "פסולה", "תחת", "העור", "כשרה"]

abbrev hidingValid (loc : Nat) : Bool := loc == 1
abbrev citing (p : Person) : Person := if p = «rav-yehudah-b-yechezkel» then «rav» else p

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "החליד"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 8 = ["החליד", "את", "הסכין", "בין", "סימן", "לסימן", "ופסקו", "פסולה"]) ∧
    (hidingValid 0 = false ∧ citing «rav-yehudah-b-yechezkel» = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 3 = ["תחת", "העור", "כשרה"]) ∧
    (hidingValid 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnifeHiddenBetweenSimanim
