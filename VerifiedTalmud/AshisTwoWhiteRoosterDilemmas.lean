import VerifiedTalmud.Catalog
/-! 14b:4–5. A genuine request for an unsuitable alternative would count against intended worship. The model tests that inference, leaving sincerity open. The same conduct permits two readings, genuine flexibility or pretense. The text leaves the questions unresolved. -/
namespace Talmud.AshisTwoWhiteRoosterDilemmas
open Catalog

def paragraph4 : List String := ["בעי", "רב", "אשי", "תרנגול", "לבן", "קטוע", "למי", "מהו", "למכור", "לו", "תרנגול", "לבן", "שלם", "מי", "אמרינן", "מדקאמר", "קטוע", "לאו", "לעבודת", "כוכבים", "קבעי", "או", "דלמא", "איערומי", "קא", "מערים"]
def paragraph5 : List String := ["את\"ל", "האי", "איערומי", "הוא", "דקא", "מערים", "תרנגול", "לבן", "למי", "תרנגול", "לבן", "למי", "ויהבו", "ליה", "שחור", "ושקל", "ויהבו", "ליה", "אדום", "ושקל", "מהו", "למכור", "לו", "לבן", "מי", "אמרינן", "כיון", "דיהבו", "שחור", "ושקל", "אדום", "ושקל", "לאו", "לעבודת", "כוכבים", "קא", "בעי", "או", "דלמא", "איערומי", "קא", "מערים", "תיקו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev inference (alternative genuine : Bool) := alternative && genuine

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["תרנגול", "לבן", "קטוע", "למי"] ∧
     (words.drop 15).take 6 = ["מדקאמר", "קטוע", "לאו", "לעבודת", "כוכבים", "קבעי"]) ∧
    (inference true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 38).take 8 = ["ויהבו", "ליה", "שחור", "ושקל", "ויהבו", "ליה", "אדום", "ושקל"] ∧
     (words.drop 65).take 4 = ["איערומי", "קא", "מערים", "תיקו:"]) ∧
    (inference true true ≠ inference true false ∧ words.getLast? = some "תיקו:") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshisTwoWhiteRoosterDilemmas
