import VerifiedTalmud.Catalog
/-! 88b:8. Reish Lakish’s buyer differs from a buyer who must take through the son’s possession exactly if the son sold and predeceased the father, who has since died. The father’s death changes the buyer’s present enjoyment exactly where the son made the sale. -/
namespace Talmud.LakishAndTheSonsSale
open Catalog

def words : List String := ["ר'", "שמעון", "בן", "לקיש", "אומר", "קנה", "לוקח", "כי", "קתני", "מתני'", "מכר", "הבן", "אין", "ללוקח", "עד", "שימות", "האב", "כי", "מיית", "אב", "מיהת", "אית", "ליה", "ללוקח", "לא", "שנא", "לא", "מת", "הבן", "בחיי", "האב", "דאתו", "לידיה", "דבן", "ולא", "שנא", "מת", "הבן", "בחיי", "האב", "דלא", "אתו", "לידיה", "דבן", "קנה", "לוקח"]

def buyer (sold fatherDead : Bool) := sold && fatherDead
def throughSon (sold fatherDead survived : Bool) := buyer sold fatherDead && survived

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (sold dead survived : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 5 = ["אין", "ללוקח", "עד", "שימות", "האב"] ∧
     (words.drop 36).take 10 = ["מת", "הבן", "בחיי", "האב", "דלא", "אתו", "לידיה", "דבן", "קנה", "לוקח"]) ∧
    (buyer sold dead ≠ throughSon sold dead survived ↔ sold = true ∧ dead = true ∧ survived = false) := by
  refine ⟨by decide, ?_⟩
  cases sold <;> cases dead <;> cases survived <;> decide

theorem consequence (sold : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 7 = ["כי", "מיית", "אב", "מיהת", "אית", "ליה", "ללוקח"]) ∧
    (buyer sold false ≠ buyer sold true ↔ sold = true) := by
  refine ⟨by decide, ?_⟩
  cases sold <;> decide

end Talmud.LakishAndTheSonsSale
