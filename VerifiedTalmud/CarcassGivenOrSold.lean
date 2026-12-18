import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 114b:12–13. Two recipients, each by two modes of transfer. To the resident alien by gift and to the gentile by sale. -/
namespace Talmud.CarcassGivenOrSold
open Catalog

def paragraph12 : List String := ["לעובד", "כוכבים", "בנתינה", "מנין", "ת\"ל", "תתננה", "או", "מכור", "לנכרי", "נמצא", "אחד", "גר", "ואחד", "עובד", "כוכבים", "בין", "במכירה", "בין", "בנתינה", "דברי", "ר\"מ", "רבי", "יהודה", "אומר", "דברים", "ככתבן", "לגר", "בנתינה", "ולעובד", "כוכבים", "במכירה"]
def paragraph13 : List String := ["מ\"ט", "דרבי", "יהודה", "אי", "ס\"ד", "כדקאמר", "ר\"מ", "לכתוב", "רחמנא", "לא", "תאכלו", "כל", "נבלה", "לגר", "אשר", "בשעריך", "תתננה", "ואכלה", "ומכור", "או", "למה", "לי", "ש\"מ", "לדברים", "ככתבן", "הוא", "דאתא", "לגר", "בנתינה", "ולעובד", "כוכבים", "במכירה"]

def words : List String := paragraph12 ++ paragraph13
abbrev ways (recipients modes : Nat) := recipients * modes
abbrev asWritten (toGentile bySale : Bool) := toGentile == bySale

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["רבי", "יהודה", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph12.drop 19).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem textualCase  :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 10 = ["נמצא", "אחד", "גר", "ואחד", "עובד", "כוכבים", "בין", "במכירה", "בין", "בנתינה"]) ∧
    (ways 2 2 = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g s : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 4 = ["ומכור", "או", "למה", "לי"]) ∧
    (asWritten false false = true ∧ asWritten true true = true ∧ (asWritten g s = true ↔ g = s))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.CarcassGivenOrSold
