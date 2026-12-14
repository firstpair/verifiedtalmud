import VerifiedTalmud.Catalog
/-! 66b:22–23. The first flag records that his own burden stays with him, the second that he takes on the ant’s burden, which may be another person’s fever. In the corrected formula both burdens rest on the ant. It is turned seven times around his head and poured back, so nothing of the loan is kept. -/
namespace Talmud.BurdenOnTheAnt
open Catalog

def paragraph22 : List String := ["ואי", "לא", "ליתוב", "אפרשת", "דרכים", "וכי", "חזי", "שומשמנא", "גמלא", "דדרי", "מידי", "לישקליה", "ולישדייה", "בגובתא", "דנחשא", "וליסתמיא", "באברא", "וליחתמי", "בשיתין", "גושפנקי", "ולברזוליה", "ולידריה", "ולימא", "ליה", "טעונך", "עלי", "וטעונאי", "עלך", "אמר", "ליה", "רב", "אחא", "בריה", "דרב", "הונא", "לרב", "אשי", "ודילמא", "איניש", "אשכחיה", "ואיפסק", "ביה", "אלא", "לימא", "ליה", "טעונאי", "וטעונך", "עלך"]
def paragraph23 : List String := ["ואי", "לא", "לישקול", "כוזא", "חדתא", "וליזיל", "לנהרא", "ולימא", "ליה", "נהרא", "נהרא", "אוזפן", "כוזא", "דמיא", "לאורחא", "דאיקלע", "לי", "וליהדר", "שב", "זימני", "על", "רישיה", "ולשדיין", "לאחוריה", "ולימא", "ליה", "נהרא", "נהרא", "שקול", "מיא", "דיהבת", "לי", "דאורחא", "דאיקלע", "לי", "ביומיה", "אתא", "וביומיה", "אזל"]

def words : List String := paragraph22 ++ paragraph23
abbrev burdenOnPatient (ownKept antsTaken : Bool) := ownKept || antsTaken
abbrev waterKept (borrowed returned : Nat) : Nat := borrowed - returned
abbrev turns : Nat := 7

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 30).take 5 = ["רב", "אחא", "בריה", "דרב", "הונא"]) else
  if p = «rav-ashi» then decide ((words.drop 35).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 37).take 5 = ["ודילמא", "איניש", "אשכחיה", "ואיפסק", "ביה"]) ∧
    (burdenOnPatient false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 65).take 5 = ["וליהדר", "שב", "זימני", "על", "רישיה"]) ∧
    (waterKept 1 1 = 0 ∧ waterKept 1 0 = 1 ∧ 1 < turns ∧ turns = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurdenOnTheAnt
