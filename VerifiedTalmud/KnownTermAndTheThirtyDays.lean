import VerifiedTalmud.Catalog
/-! 136a:19. Rav Ashi invokes Rav Yehuda’s report in Shmuel’s name about Rabban Shimon ben Gamliel. Within thirty days, the reply supplies independent knowledge of a full term, the other ground for the classification in this model. Allowing known completion of the term changes a test based on the passage of thirty days alone exactly when the period has not elapsed and the term is known. -/
namespace Talmud.KnownTermAndTheThirtyDays
open Catalog

def words : List String := ["רב", "אשי", "איקלע", "בי", "רב", "כהנא", "איתרע", "ביה", "מילתא", "בגו", "תלתין", "יומין", "חזייה", "דיתיב", "וקא", "מתאבל", "עילויה", "אמר", "ליה", "לא", "סבר", "ליה", "מר", "להא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבן", "שמעון", "בן", "גמליאל", "אמר", "ליה", "קים", "לי", "בגויה", "שכלו", "לו", "חדשיו"]

def evidence (thirtyPassed termKnown : Bool) := thirtyPassed || termKnown

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 1 = ["שמואל"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 30).take 4 = ["כרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 3 = ["בגו", "תלתין", "יומין"] ∧
     (words.drop 29).take 5 = ["הלכה", "כרבן", "שמעון", "בן", "גמליאל"] ∧
     (words.drop 36).take 6 = ["קים", "לי", "בגויה", "שכלו", "לו", "חדשיו"]) ∧
    (evidence false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p k : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 3 = ["בגו", "תלתין", "יומין"] ∧
     (words.drop 36).take 6 = ["קים", "לי", "בגויה", "שכלו", "לו", "חדשיו"]) ∧
    (evidence p k ≠ p ↔ p = false ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

end Talmud.KnownTermAndTheThirtyDays
