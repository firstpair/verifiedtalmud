import VerifiedTalmud.Catalog
/-! 12a:10. Shmuel states the reason of the tanna of our mishna. The first flag is that he states the tanna’s reason; the second that it is his own view. He does not hold that view himself. The first flag is that he states the tanna’s reason; the second that it is his own view. -/
namespace Talmud.ShmuelGivesOurTannasReason
open Catalog

def words : List String := ["שמואל", "טעמא", "דתנא", "דידן", "קאמר", "וליה", "לא", "סבירא", "ליה"]

abbrev shmuelHolds (statesTanna ownView : Bool) : Bool := statesTanna && !ownView

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["שמואל", "טעמא", "דתנא", "דידן", "קאמר"]) ∧
    (shmuelHolds true false = true ∧ shmuelHolds false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["וליה", "לא", "סבירא", "ליה"]) ∧
    (shmuelHolds t true = false ∧ shmuelHolds true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShmuelGivesOurTannasReason
