import VerifiedTalmud.Catalog
/-! 79a:14. The ruling about one who steals the offspring of a usufruct animal continues at 79b:1. List each chain from the reporter back to its source. Both versions run through Rabbi Oshaya to Rabbi Yannai. The dispute concerns only who reported it. -/
namespace Talmud.TwoChainsForTheStolenOffspring
open Catalog

def words : List String := ["א\"ר", "זירא", "א\"ר", "אושעיא", "אמר", "ר'", "ינאי", "ואמרי", "לה", "אמר", "ר'", "אבא", "א\"ר", "אושעיא", "א\"ר", "ינאי", "הגונב"]

def chainA2145 : List Person := [«rav-zera», «rabbi-oshaya», «rabbi-yannai»]
def chainB2145 : List Person := [«rabbi-abba», «rabbi-oshaya», «rabbi-yannai»]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["א\"ר", "זירא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 2).take 2 = ["א\"ר", "אושעיא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 4).take 3 = ["אמר", "ר'", "ינאי"]) else
  if p = «rabbi-abba» then decide ((words.drop 9).take 3 = ["אמר", "ר'", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 7 = ["א\"ר", "זירא", "א\"ר", "אושעיא", "אמר", "ר'", "ינאי"] ∧
     (words.drop 7).take 5 = ["ואמרי", "לה", "אמר", "ר'", "אבא"]) ∧
    (chainA2145.tail = chainB2145.tail ∧ chainA2145.head? ≠ chainB2145.head?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 12).take 5 = ["א\"ר", "אושעיא", "א\"ר", "ינאי", "הגונב"]) ∧
    (∀ c ∈ [chainA2145, chainB2145], c.drop 1 = [«rabbi-oshaya», «rabbi-yannai»] ∧ c.getLast? = some «rabbi-yannai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoChainsForTheStolenOffspring
