import VerifiedTalmud.Catalog
/-! 67b:6–7. The numbers are the questions each Sage asked. Rav Yosef asks three: if it left and died, if part of it left, and if it reached the open air; all remain unresolved. With the same numbers: Rav Ashi asks three more, onto the roof of the date, onto its pit, and from date to date; these too stand. Together six questions are left unresolved. -/
namespace Talmud.WormThatLeftTheDate
open Catalog

def paragraph6 : List String := ["בעי", "רב", "יוסף", "פרשה", "ומתה", "מהו", "מקצתה", "מהו", "לאויר", "העולם", "מהו", "תיקו"]
def paragraph7 : List String := ["בעי", "רב", "אשי", "לגג", "תמרה", "מהו", "לגג", "גרעינתה", "מהו", "מתמרה", "לתמרה", "מהו", "תיקו"]

def words : List String := paragraph6 ++ paragraph7
abbrev unresolved (yosef ashi : Nat) : Nat := yosef + ashi

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 3 = ["רב", "יוסף", "פרשה"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 3 = ["רב", "אשי", "לגג"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 9 = ["פרשה", "ומתה", "מהו", "מקצתה", "מהו", "לאויר", "העולם", "מהו", "תיקו"]) ∧
    (unresolved 3 0 = 3 ∧ unresolved 3 a ≥ 3) := by
  refine ⟨by decide, ?_⟩
  unfold unresolved
  omega

theorem consequence (x : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 10 = ["לגג", "תמרה", "מהו", "לגג", "גרעינתה", "מהו", "מתמרה", "לתמרה", "מהו", "תיקו"]) ∧
    (unresolved 3 3 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WormThatLeftTheDate
