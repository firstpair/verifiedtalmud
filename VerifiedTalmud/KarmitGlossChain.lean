import VerifiedTalmud.Catalog
/-! 35a:11. Read the object of each question in the discussion of Rabbi Yoḥanan ben Nuri’s ruling. The word after Abaye and the word after Rav Pappa’s name are both the term asked about in the second question. -/
namespace Talmud.KarmitGlossChain
open Catalog

def words : List String := ["וכן", "היה", "רבי", "יוחנן", "בן", "נורי", "אומר", "קרמית", "חייבת", "בחלה", "מאי", "קרמית", "אמר", "אביי", "שיצניתא", "מאי", "שיצניתא", "אמר", "רב", "פפא", "שיצניתא", "דמשתכחא", "ביני", "כלניתא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 10).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  if p = «rav-pappa» then decide ((words.drop 19).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 10).take 4 = ["מאי", "קרמית", "אמר", "אביי"] ∧
     (words.drop 15).take 5 = ["מאי", "שיצניתא", "אמר", "רב", "פפא"]) ∧
    (hits.map (fun i => letters (words.getD (i+1) "")) = ["קרמית","שיצניתא"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 4 = ["אביי", "שיצניתא", "מאי", "שיצניתא"] ∧
     (words.drop 17).take 7 = ["אמר", "רב", "פפא", "שיצניתא", "דמשתכחא", "ביני", "כלניתא"]) ∧
    (let x := letters (words.getD (hits.reverse.headD 0 + 1) ""); letters (words.getD 14 "") = x ∧ letters (words.getD 20 "") = x) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KarmitGlossChain
