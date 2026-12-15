import VerifiedTalmud.Catalog
/-! 126a:7. The first flag marks a ruling (following Rabban Shimon ben Gamliel, 126a:6) that the item may be moved only if prepared beforehand, the second a mishna that permits all covers of vessels. The Gemara asks whether Rabbi Yoḥanan really said so, since the mishna seems to say otherwise. The flags are as before. The challenge rests on the mishna “all covers of vessels”; without such a mishna the ruling would stand unchallenged. -/
namespace Talmud.DidRabbiYochananSayThisOfCovers
open Catalog

def words : List String := ["ומי", "אמר", "רבי", "יוחנן", "הכי", "והתנן", "כל", "כסויי", "הכלים"]

abbrev challenged (rulingNeedsPreparation mishnaAllCovers : Bool) : Bool := rulingNeedsPreparation && mishnaAllCovers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["ומי", "אמר", "רבי", "יוחנן", "הכי"]) ∧
    (challenged true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["והתנן", "כל", "כסויי", "הכלים"]) ∧
    (challenged r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DidRabbiYochananSayThisOfCovers
