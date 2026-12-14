import VerifiedTalmud.Catalog
/-! 3b:7–9. The one who spoke coarsely of a lizard’s tail; he had served at the altar but brought the investigation on himself. Ordinarily a priest who served at the altar is not investigated; there he disgraced himself. -/
namespace Talmud.PriestWhoGotTheLizardsTail
open Catalog

def paragraph7 : List String := ["הנהו", "תלתא", "כהני", "חד", "אמר", "להו", "הגיעני", "כפול", "וחד", "אמר", "הגיעני", "כזית", "וחד", "אמר", "הגיעני", "כזנב", "הלטאה", "בדקו", "אחריו", "ומצאו", "בו", "שמץ", "פסול"]
def paragraph8 : List String := ["והא", "(תניא)", "אין", "בודקין", "מן", "המזבח", "ולמעלה"]
def paragraph9 : List String := ["לא", "תימא", "שמץ", "פסול", "אלא", "אימא", "שחץ", "פסול", "ואי", "בעית", "אימא", "שאני", "התם", "דאיהו", "דארע", "נפשיה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev lineageChecked (servedAtAltar ownArrogance : Bool) := !servedAtAltar || ownArrogance

theorem textualCase  :
    ((words.drop 12).take 5 = ["וחד", "אמר", "הגיעני", "כזנב", "הלטאה"]) ∧
    (lineageChecked true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 5 = ["שאני", "התם", "דאיהו", "דארע", "נפשיה"]) ∧
    (lineageChecked true false = false ∧ lineageChecked false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestWhoGotTheLizardsTail
