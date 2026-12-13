import VerifiedTalmud.Catalog
/-! 51b:7. The first token introduces the longer name. The second occurrence introduces the explanation. The action precedes the request for grounds. The second occurrence of Rav follows that request. -/
namespace Talmud.IsaacBullAttribution
open Catalog

def words : List String := ["ההוא", "תורא", "דנפל", "ואישתמע", "קל", "נגיחותיה", "על", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "שקל", "משופרי", "שופרי", "אמרי", "ליה", "רבנן", "מנא", "לך", "הא", "א\"ל", "הכי", "אמר", "רב", "צפרניו", "נועץ", "עד", "שמגיע", "לארץ"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 7).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 12).take 1 = ["מרתא"]) else
  if p = «rav» then decide ((words.drop 25).take 2 = ["רב", "צפרניו"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["רב", "יצחק", "בר", "שמואל", "בר", "מרתא"] ∧
     (words.drop 23).take 4 = ["הכי", "אמר", "רב", "צפרניו"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 5 = 12 ∧ hits.getLast?.getD 0 + 1 = 26) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 3 = ["שקל", "משופרי", "שופרי"] ∧
     (words.drop 19).take 3 = ["מנא", "לך", "הא"] ∧
     (words.drop 26).take 2 = ["צפרניו", "נועץ"]) ∧
    (hits.headD 0 < 13 ∧ 13 < 19 ∧ 19 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsaacBullAttribution
