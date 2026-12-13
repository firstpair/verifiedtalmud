import VerifiedTalmud.Catalog
/-! 12a:7. The householder identifies the venue, not the individual author. Compare the actual words for delousing and reading. -/
namespace Talmud.UpperRoomLamp
open Catalog

def checking : List String := ["אין", "פולין", "לאור", "הנר"]
def readingClause : List String := ["ואין", "קורין", "לאור", "הנר"]
def conclusion : List String := ["דתרוייהו", "שמא", "יטה", "ש\"מ"]

def recordAt (host : Person) (clause : List String) := host = «hananyah-b-hizkiyah-b-garon» ∧ (clause = checking ∨ clause = readingClause)

theorem shared (l : List String) (h : recordAt «hananyah-b-hizkiyah-b-garon» l) :
    l.drop 2 = ["לאור", "הנר"] := by
  rcases h.2 with rfl | rfl <;> decide

theorem recover (l : List String) (h : recordAt «hananyah-b-hizkiyah-b-garon» l) :
    (l[1]? = some "קורין" ↔ l = readingClause) ∧ (l[1]? = some "פולין" ↔ l = checking) := by
  rcases h.2 with rfl | rfl <;> decide

theorem inference : conclusion.take 3 = ["דתרוייהו","שמא","יטה"] := by decide

end Talmud.UpperRoomLamp
