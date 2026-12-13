import VerifiedTalmud.Catalog
/-! 45a:17–19. The narrative and the supporting citation each supply the same sequence. The permission question precedes the court objection. The question of success follows it and precedes the repeated reply. -/
namespace Talmud.DavidKeilahReply
open Catalog

def paragraph17 : List String := ["תנא", "קעילה", "עיר", "הסמוכה", "לספר", "היתה", "והם", "לא", "באו", "אלא", "על", "עסקי", "תבן", "וקש", "דכתיב", "והמה", "שוסים", "את", "הגרנות", "וכתיב", "(שמואל", "א", "כג,", "ב)", "וישאל", "דוד", "בה'", "לאמר", "האלך", "והכיתי", "בפלשתים", "האלה", "ויאמר", "ה'", "אל", "דוד", "לך", "והכית", "בפלשתים", "והושעת", "את", "קעילה"]
def paragraph18 : List String := ["מאי", "קמבעיא", "ליה", "אילימא", "אי", "שרי", "אי", "אסור", "הרי", "בית", "דינו", "של", "שמואל", "הרמתי", "קיים"]
def paragraph19 : List String := ["אלא", "אי", "מצלח", "אי", "לא", "מצלח", "דיקא", "נמי", "דכתיב", "לך", "והכית", "בפלשתים", "והושעת", "את", "קעילה", "ש\"מ:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 36).take 6).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 25).take 1 = ["דוד"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 54).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 32).take 4 = ["ויאמר", "ה'", "אל", "דוד"] ∧
     (words.drop 63).take 3 = ["דיקא", "נמי", "דכתיב"]) ∧
    (hits = [36, 66]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 46).take 4 = ["אי", "שרי", "אי", "אסור"] ∧
     (words.drop 51).take 4 = ["בית", "דינו", "של", "שמואל"] ∧
     (words.drop 58).take 5 = ["אי", "מצלח", "אי", "לא", "מצלח"]) ∧
    (hits.headD 0 < 46 ∧ 46 < 51 ∧ 51 < 58 ∧ 58 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidKeilahReply
