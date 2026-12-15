import VerifiedTalmud.Catalog
/-! 30b:6–8. The first flag says the Temple was standing, the second that the witnesses came before minḥa. After the Levites erred in the song, testimony was accepted only until minḥa while the Temple stood. That testimony be accepted all day again: without the Temple the time of day no longer matters. -/
namespace Talmud.NewMoonTestimonyBeforeMinha
open Catalog

def paragraph6 : List String := ["אחת", "נשתהו", "העדים", "מלבוא", "ונתקלקלו", "הלוים", "בשיר", "התקינו", "שלא", "יהו", "מקבלין", "אלא", "עד", "המנחה"]
def paragraph7 : List String := ["ואם", "באו", "עדים", "מן", "המנחה", "ולמעלה", "נוהגין", "אותו", "היום", "קודש", "ולמחר", "קודש"]
def paragraph8 : List String := ["משחרב", "בית", "המקדש", "התקין", "רבן", "יוחנן", "בן", "זכאי", "שיהו", "מקבלין", "עדות", "החדש", "כל", "היום:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev acceptTestimony (templeStanding beforeMinha : Bool) : Bool := !templeStanding || beforeMinha

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 30).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 7).take 7 = ["התקינו", "שלא", "יהו", "מקבלין", "אלא", "עד", "המנחה"]) ∧
    (acceptTestimony true false = false ∧ acceptTestimony true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 34).take 4 = ["שיהו", "מקבלין", "עדות", "החדש"]) ∧
    (acceptTestimony false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NewMoonTestimonyBeforeMinha
