import VerifiedTalmud.Catalog
/-! 68b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SolomonBrickSignal
open Catalog

def words : List String := ["כי", "מטא", "להתם", "לא", "עיילוה", "לגביה", "דשלמה", "עד", "תלתא", "יומי", "יומא", "קמא", "אמר", "להו", "אמאי", "לא", "קא", "בעי", "לי", "מלכא", "לגביה", "א\"ל", "אנסיה", "מישתיא", "שקל", "לבינתא", "אותיב", "אחברתה", "אתו", "אמרו", "ליה", "לשלמה", "אמר", "להו", "הכי", "אמר", "לכו", "הדור", "אשקיוה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «king-solomon» then atWords ["דשלמה"] else
  []

theorem premise :
    witness «king-solomon» = [6] ∧
    atWords ["עד", "תלתא", "יומי"] = [7] ∧
    atWords ["יומא", "קמא"] = [10] ∧
    atWords ["אנסיה", "מישתיא"] = [22] := by decide

theorem analysis :
    witness «king-solomon» = [6] ∧
    atWords ["שקל", "לבינתא", "אותיב", "אחברתה"] = [24] ∧
    atWords ["אמרו", "ליה", "לשלמה"] = [29] ∧
    atWords ["הדור", "אשקיוה"] = [37] := by decide

end Talmud.SolomonBrickSignal
