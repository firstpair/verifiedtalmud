import VerifiedTalmud.Catalog
/-! 8a:24. Rav Yosef names Rav Yehuda as the one who spoke to him. Record the direction of that conversation separately from the order of the names. The lemma concerns two riders. The Hebrew segment ends with the name of Rav Yehuda, leaving the actual statement to the continuation. -/
namespace Talmud.YosefReportsAnAddressToHim
open Catalog

def words : List String := ["היו", "שנים", "רוכבין:", "אמר", "רב", "יוסף", "אמר", "לי", "רב", "יהודה"]

abbrev mention1226 := [«rav-yosef-b-chiyya»,«rav-yehudah-b-yechezkel»]
abbrev speech1226 := [«rav-yehudah-b-yechezkel»,«rav-yosef-b-chiyya»]
abbrev afterNames1226 := words.drop 10

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 4).take 2 = ["רב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 7 = ["אמר", "רב", "יוסף", "אמר", "לי", "רב", "יהודה"]) ∧
    (mention1226.reverse = speech1226 ∧ speech1226.head? = some «rav-yehudah-b-yechezkel» ∧ speech1226.getLast? = some «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 10 = ["היו", "שנים", "רוכבין:", "אמר", "רב", "יוסף", "אמר", "לי", "רב", "יהודה"]) ∧
    (words.length = 10 ∧ afterNames1226 = [] ∧ mention1226 ≠ speech1226) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefReportsAnAddressToHim
