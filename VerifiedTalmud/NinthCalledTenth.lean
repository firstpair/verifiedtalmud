import VerifiedTalmud.Catalog
/-! 59a:8. The first flag follows Rabbi Shimon ben Yehuda, the second records that the name “tenth” was removed from the true tenth. His words, cited in the name of Rabbi Shimon, continue on the next page. The model assumes the anonymous view that the ninth called tenth is sanctified in any case. -/
namespace Talmud.NinthCalledTenth
open Catalog

def words : List String := ["תני", "תנא", "קמיה", "דרב", "ששת", "הא", "מני", "ר\"ש", "בן", "יהודה", "היא", "דתניא", "ר\"ש", "בן", "יהודה", "אומר", "משום", "ר\"ש"]

abbrev ninthSacred (followsShimonBenYehuda tenthNameRemoved : Bool) := !followsShimonBenYehuda || tenthNameRemoved

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 3 = ["קמיה", "דרב", "ששת"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 8).take 3 = ["בן", "יהודה", "היא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 0).take 7 = ["תני", "תנא", "קמיה", "דרב", "ששת", "הא", "מני"]) ∧
    (ninthSacred true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 8).take 4 = ["בן", "יהודה", "היא", "דתניא"]) ∧
    (ninthSacred false false = true ∧ ninthSacred true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NinthCalledTenth
