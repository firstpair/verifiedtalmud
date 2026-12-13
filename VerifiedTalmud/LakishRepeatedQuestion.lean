import VerifiedTalmud.Catalog
/-! 54a:4–5. The second occurrence adds a conjunction to its opening word. Punctuation removal alone does not remove this prefix. The question follows the report of Rav’s ruling. The second form begins two words later before Rabbi Yoḥanan replies. -/
namespace Talmud.LakishRepeatedQuestion
open Catalog

def paragraph4 : List String := ["כי", "סליק", "רב", "חייא", "בר", "יוסף", "אשכחינהו", "לרבי", "יוחנן", "וריש", "לקיש", "דיתבי", "וקאמרי", "דרוסה", "שאמרו", "צריכה", "בדיקה", "כנגד", "בני", "מעיים", "אמר", "להו", "האלהים", "מורי", "בה", "רב", "מכפא", "ועד", "אטמא", "א\"ל", "ריש", "לקיש", "מנו", "רב", "ומנו", "רב", "ולא", "ידענא", "ליה"]
def paragraph5 : List String := ["א\"ר", "יוחנן", "ולא", "נהירא", "ליה", "לאותו", "תלמיד", "ששימש", "את", "רבי", "רבה", "ור'", "חייא", "והאלהים", "כל", "אותן", "שנים", "ששימש", "אותו", "תלמיד", "בישיבה", "אני", "שמשתי", "בעמידה", "ומאן", "גבר", "הוא", "גבר", "בכולא"]

def words : List String := paragraph4 ++ paragraph5
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 32).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 6 = ["ריש", "לקיש", "מנו", "רב", "ומנו", "רב"] ∧
     (words.drop 36).take 3 = ["ולא", "ידענא", "ליה"]) ∧
    (hits = [32]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 3 = ["מורי", "בה", "רב"] ∧
     (words.drop 32).take 4 = ["מנו", "רב", "ומנו", "רב"] ∧
     (words.drop 40).take 3 = ["יוחנן", "ולא", "נהירא"]) ∧
    (23 < hits.headD 0 ∧ hits.headD 0 + 2 = 34 ∧ 34 < 40) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LakishRepeatedQuestion
