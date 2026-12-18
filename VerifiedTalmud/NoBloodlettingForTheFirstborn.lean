import VerifiedTalmud.Catalog
/-! 56b:1. The flags say whether Rabbi Yehuda’s view applies and whether the animal would die. Even if it would die, no bloodletting. -/
namespace Talmud.NoBloodlettingForTheFirstborn
open Catalog

def words : List String := ["אף", "נשחט", "על", "אותו", "מום", "רבי", "יהודה", "אומר", "אפילו", "מת", "אין", "מקיזין", "לו", "את", "הדם"]

abbrev letBlood2409 (yehuda wouldDie : Bool) : Bool := !yehuda && wouldDie

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["אף", "נשחט", "על", "אותו", "מום"]) ∧
    (letBlood2409 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 7 = ["אפילו", "מת", "אין", "מקיזין", "לו", "את", "הדם"]) ∧
    (letBlood2409 true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NoBloodlettingForTheFirstborn
