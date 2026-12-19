import VerifiedTalmud.Catalog
/-! 30b:5. The passage tests acceptance of the duties of each office. One exception defeats acceptance in both. Model rejection of any service entrusted to Aaron’s descendants as disqualifying for this share. Other possible bars are held fixed. -/
namespace Talmud.ServiceWithoutReservations
open Catalog

def words : List String := ["וכן", "בן", "לוי", "שבא", "לקבל", "דברי", "לויה", "וכהן", "שבא", "לקבל", "דברי", "כהונה", "חוץ", "מדבר", "אחד", "אין", "מקבלין", "אותו", "שנאמר", "(ויקרא", "ז,", "לג)", "המקריב", "את", "דם", "השלמים", "וגו'", "העבודה", "המסורה", "לבני", "אהרן", "כל", "כהן", "שאינו", "מודה", "בה", "אין", "לו", "חלק", "בכהונה"]

inductive Office where
  | levite | priest
  deriving DecidableEq
def accepted (_rank : Office) (reservations : Nat) := decide (reservations = 0)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 29).take 2 = ["לבני", "אהרן"]) else
  false

theorem textualCase (office : Office) :
    (inPassage «aaron» = true ∧
     (words.drop 1).take 11 = ["בן", "לוי", "שבא", "לקבל", "דברי", "לויה", "וכהן", "שבא", "לקבל", "דברי", "כהונה"] ∧
     (words.drop 12).take 6 = ["חוץ", "מדבר", "אחד", "אין", "מקבלין", "אותו"]) ∧
    (accepted office 1 = false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 27).take 13 = ["העבודה", "המסורה", "לבני", "אהרן", "כל", "כהן", "שאינו", "מודה", "בה", "אין", "לו", "חלק", "בכהונה"]) ∧
    (accepted .priest n = false ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [accepted]
  omega

end Talmud.ServiceWithoutReservations
