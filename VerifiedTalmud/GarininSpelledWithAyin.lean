import VerifiedTalmud.Catalog
/-! 77b:1. The question offers two spellings of the word for seeds, one with alef and one with ayin; without a derivation neither is chosen. Rava bar Ulla derives the word from “and it shall be subtracted” (venigra), so of the two spellings the one with ayin is correct. -/
namespace Talmud.GarininSpelledWithAyin
open Catalog

def words : List String := ["גראינין", "או", "גרעינין", "אמר", "רבא", "בר", "עולא", "(ויקרא", "כז,", "יח)", "ונגרע", "מערכך"]

abbrev spelledWithAyin (options : Nat) (fromSubtract : Bool) : Bool := decide (options = 2) && fromSubtract

def inPassage (p : Person) : Bool :=
  if p = «rava-bar-ulla» then decide ((words.drop 4).take 3 = ["רבא", "בר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «rava-bar-ulla» = true ∧
     (words.drop 0).take 3 = ["גראינין", "או", "גרעינין"]) ∧
    (spelledWithAyin 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava-bar-ulla» = true ∧
     (words.drop 10).take 2 = ["ונגרע", "מערכך"]) ∧
    (spelledWithAyin 2 true = true ∧ spelledWithAyin 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarininSpelledWithAyin
