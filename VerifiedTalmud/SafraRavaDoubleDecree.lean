import VerifiedTalmud.Catalog
/-! 21b:6. The first occurrence ends directly before Rava’s intervention. The second is in his question. One closing word of the question intervenes before the example. The paternal grandmother enters after the maternal one. -/
namespace Talmud.SafraRavaDoubleDecree
open Catalog

def words : List String := ["אמר", "רב", "ספרא", "היא", "גופה", "גזירה", "ואנן", "ניקום", "ונגזור", "גזירה", "לגזירה", "אמר", "רבא", "אטו", "כולהו", "לאו", "גזירה", "לגזירה", "נינהו", "אמו", "ערוה", "אם", "אמו", "שניה", "וגזרו", "על", "אם", "אביו", "משום", "אם", "אמו", "וטעמא", "מאי", "כולהו", "דבי", "אימא", "רבתי", "קרו", "ליה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 1 = ["ספרא"]) else
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "ספרא"] ∧
     (words.drop 8).take 3 = ["ונגזור", "גזירה", "לגזירה"] ∧
     (words.drop 11).take 2 = ["אמר", "רבא"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 2 = 11 ∧ 11 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["אמו", "ערוה", "אם", "אמו", "שניה"] ∧
     (words.drop 26).take 5 = ["אם", "אביו", "משום", "אם", "אמו"]) ∧
    (hits.getLast?.getD 0 + 3 = 19 ∧ 21 < 26) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SafraRavaDoubleDecree
