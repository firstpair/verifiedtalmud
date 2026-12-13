import VerifiedTalmud.Catalog
/-! 97a:6. The first mention names the authority followed. The second supplies the patronymic in the chain of transmission. The full attribution precedes the exemption. The inference marker immediately follows that exemption. -/
namespace Talmud.DanielRepeatedRationale
open Catalog

def words : List String := ["א\"ל", "אנא", "כרב", "דניאל", "סבירא", "לי", "דאמר", "רב", "דניאל", "בר", "רב", "קטינא", "אמר", "רב", "התוקף", "בעבדו", "של", "חבירו", "ועשה", "בו", "מלאכה", "פטור", "אלמא", "ניחא", "ליה", "דלא", "ליסתרי", "עבדיה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 3).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rebbi-daniel-b-rav-qatina» then decide ((words.drop 3).take 1 = ["דניאל"]) else
  if p = «rav» then decide ((words.drop 7).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-daniel-b-rav-qatina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 4 = ["כרב", "דניאל", "סבירא", "לי"] ∧
     (words.drop 7).take 5 = ["רב", "דניאל", "בר", "רב", "קטינא"]) ∧
    (hits = [3, 8]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-daniel-b-rav-qatina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 7 = ["רב", "דניאל", "בר", "רב", "קטינא", "אמר", "רב"] ∧
     (words.drop 21).take 2 = ["פטור", "אלמא"]) ∧
    (hits.headD 0 < 8 ∧ 8 < 21 ∧ 21 + 2 = 23) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DanielRepeatedRationale
