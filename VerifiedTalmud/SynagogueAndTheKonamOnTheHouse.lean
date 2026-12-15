import VerifiedTalmud.Catalog
/-! 64a:4–5. The first flag marks Rabbi Eliezer’s view, the second a new situation unforeseen when he vowed. He allows dissolution on that basis; the Rabbis forbid. If new situations dissolve vows, vows are not dissolved properly, as the vower may not truly regret. The English names Rabbi Tzadok, who is not in this Hebrew paragraph. -/
namespace Talmud.SynagogueAndTheKonamOnTheHouse
open Catalog

def paragraph4 : List String := ["קונם", "לבית", "זה", "שאני", "נכנס", "ונעשה", "בית", "הכנסת", "אמר", "אילו", "הייתי", "יודע", "שהוא", "נעשה", "בית", "הכנסת", "לא", "הייתי", "נודר", "רבי", "אליעזר", "מתיר", "וחכמים", "אוסרין:"]
def paragraph5 : List String := ["גמ׳", "מאי", "אין", "נדרים", "אמר", "אביי", "אם", "כן", "אין", "נדרים", "ניתרין", "יפה"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayDissolve (eliezer : Bool) (newSituation : Bool) : Bool := eliezer && newSituation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 2 = ["רבי", "אליעזר"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 10 = ["אילו", "הייתי", "יודע", "שהוא", "נעשה", "בית", "הכנסת", "לא", "הייתי", "נודר"]) ∧
    (mayDissolve true n = n ∧ mayDissolve false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 6 = ["אם", "כן", "אין", "נדרים", "ניתרין", "יפה"]) ∧
    (mayDissolve false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SynagogueAndTheKonamOnTheHouse
