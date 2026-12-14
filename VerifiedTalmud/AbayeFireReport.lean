import VerifiedTalmud.Catalog
/-! 15b:26. Count the word for fire in Rava’s example and its reformulation. Compare the words immediately after fire. The passage uses this contrast to answer Abaye’s objection about mere disclosure. -/
namespace Talmud.AbayeFireReport
open Catalog

def words : List String := ["היכי", "דמי", "לישנא", "בישא", "(רבא", "אמר)", "כגון", "דאמר", "איכא", "נורא", "בי", "פלניא", "אמר", "ליה", "אביי", "מאי", "קא", "עביד", "גלויי", "מילתא", "בעלמא", "הוא", "אלא", "דמפיק", "בלישנא", "בישא", "דאמר", "היכא", "משתכח", "נורא", "אלא", "בי", "פלניא", "[דאיכא", "בשרא", "וכוורי]"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["(רבא"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 4 = ["איכא", "נורא", "בי", "פלניא"] ∧
     (words.drop 27).take 6 = ["היכא", "משתכח", "נורא", "אלא", "בי", "פלניא"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 14 ∧ 14 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 4 = ["גלויי", "מילתא", "בעלמא", "הוא"] ∧
     (words.drop 22).take 4 = ["אלא", "דמפיק", "בלישנא", "בישא"]) ∧
    (letters (words.getD (hits.headD 0 + 1) "") = letters "בי" ∧ letters (words.getD (hits.reverse.headD 0 + 1) "") = letters "אלא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeFireReport
