import VerifiedTalmud.Catalog
/-! 7b:17. The flags mark that the judge weighs the oven and that he weighs the stove. He must weigh even these against each other. The flags mark that the items are small household ones and that the case is a division of property. The word teaches that even such small items must be judged. -/
namespace Talmud.OvenAndStoveAlike
open Catalog

def words : List String := ["ובין", "גרו", "אמר", "רב", "יהודה", "אפילו", "בין", "תנור", "לכירים"]

abbrev carefulDivision (weighsOven weighsStove : Bool) : Bool := weighsOven && weighsStove
abbrev judgesEvenSmall (smallItems inheritanceCase : Bool) : Bool := inheritanceCase

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 4 = ["אמר", "רב", "יהודה", "אפילו"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 4 = ["אפילו", "בין", "תנור", "לכירים"]) ∧
    (carefulDivision true true = true ∧ carefulDivision o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 2 = ["ובין", "גרו"]) ∧
    (judgesEvenSmall s true = true ∧ judgesEvenSmall true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OvenAndStoveAlike
