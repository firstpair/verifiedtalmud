import VerifiedTalmud.Catalog
/-! 34a:11. Read the initial vav as coordination and remove just that letter. Parse the verb first and Rava second. Leave the subsequent teaching outside this citation. -/
namespace Talmud.RavasCoordinatedSpeechFormula
open Catalog

def words : List String := ["ואמר", "רבא"]

abbrev stem := words.head!.toList.drop 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["ואמר", "רבא"]) ∧
    (stem = "אמר".toList ∧ words.head!.toList.head? = "ו".toList.head?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["ואמר", "רבא"]) ∧
    (words.tail = ["רבא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasCoordinatedSpeechFormula
