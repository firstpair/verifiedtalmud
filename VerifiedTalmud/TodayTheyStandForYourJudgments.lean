import VerifiedTalmud.Catalog
/-! 41a:8–9. The first flag marks a death that the circumstances made unlikely; the verse is applied because it was decreed. The story is told to Rabba bar Sheila. The frog carried the scorpion across the river, and the scorpion stung the man. -/
namespace Talmud.TodayTheyStandForYourJudgments
open Catalog

def paragraph8 : List String := ["רבה", "בר", "שילא", "אמרו", "ליה", "שכיב", "גברא", "גבוה", "הוה", "רכיב", "גירדונא", "זוטרא", "מטא", "תיתורא", "איסתויט", "שדייה", "וקא", "שכיב", "קרי", "על", "נפשיה", "למשפטיך", "עמדו", "היום"]
def paragraph9 : List String := ["שמואל", "חזייה", "לההוא", "(קרוקיתא", "דעקרבא)", "יתיבא", "על", "אקרוקתא", "ועברה", "נהרא", "טרקא", "גברא", "ומיית", "קרי", "עליה", "למשפטיך", "עמדו", "היום"]

def words : List String := paragraph8 ++ paragraph9
abbrev befell (unlikely decreed : Bool) : Bool := unlikely && decreed
abbrev agents (frog scorpion : Nat) : Nat := frog + scorpion

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 0).take 4 = ["רבה", "בר", "שילא", "אמרו"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 2 = ["שמואל", "חזייה"]) else
  false

theorem textualCase  :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 6 = ["גברא", "גבוה", "הוה", "רכיב", "גירדונא", "זוטרא"] ∧
     (words.drop 21).take 3 = ["למשפטיך", "עמדו", "היום"]) ∧
    (befell true true = true ∧ befell true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 5 = ["ועברה", "נהרא", "טרקא", "גברא", "ומיית"]) ∧
    (agents 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TodayTheyStandForYourJudgments
