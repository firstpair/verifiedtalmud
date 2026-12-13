import VerifiedTalmud.Catalog
/-! 85a:9. Counting the complete three-word formula gives two occurrences. One follows the reference to Meir and precedes the reference to Shimon. After the mention of covering the blood, the final three words repeat the first formula exactly. That ending alone cannot distinguish the two teachings. -/
namespace Talmud.RabbiUsesTheSameCollectiveLabelTwice
open Catalog

def words : List String := ["גמ׳", "אמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ראה", "רבי", "דבריו", "של", "ר\"מ", "באותו", "ואת", "בנו", "ושנאו", "בלשון", "חכמים", "ודרבי", "שמעון", "בכסוי", "הדם", "ושנאו", "בלשון", "חכמים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 16).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 3).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabi» then decide ((words.drop 8).take 2 = ["ראה", "רבי"]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["ר\"מ"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 5 = ["ראה", "רבי", "דבריו", "של", "ר\"מ"] ∧
     (words.drop 13).take 3 = ["באותו", "ואת", "בנו"] ∧
     (words.drop 16).take 3 = ["ושנאו", "בלשון", "חכמים"]) ∧
    (hits.length = 2 ∧ 12 < hits.headD 0 ∧ hits.headD 0 + 3 ≤ 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 4 = ["ודרבי", "שמעון", "בכסוי", "הדם"] ∧
     (words.drop 16).take 3 = ["ושנאו", "בלשון", "חכמים"]) ∧
    (let i := 21 + 2; (words.drop i).map letters = formula ∧ hits.getLast? = some i) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiUsesTheSameCollectiveLabelTwice
