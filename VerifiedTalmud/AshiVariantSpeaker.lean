import VerifiedTalmud.Catalog
/-! 23b:14. Count the complete formula on either side of the variant marker. The first answer is introduced by “to them.” The second follows the name Ashi. -/
namespace Talmud.AshiVariantSpeaker
open Catalog

def words : List String := ["אמר", "להן", "כבר", "העידו", "עדים", "הראשונים", "איכא", "דאמרי", "אמר", "רב", "אשי", "כבר", "העידו", "עדים", "הראשונים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 2).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 10).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["אמר", "להן", "כבר", "העידו", "עדים", "הראשונים"] ∧
     (words.drop 8).take 7 = ["אמר", "רב", "אשי", "כבר", "העידו", "עדים", "הראשונים"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 4 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["איכא", "דאמרי", "אמר", "רב", "אשי"]) ∧
    (hits.map (fun n => letters (words.getD (n-1) "")) = ["להן","אשי"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiVariantSpeaker
