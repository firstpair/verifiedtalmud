import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26a:15–16. The baraita holds that Jerusalem was not divided among the tribes, so the houses are not theirs. The sage who adds beds is named only by abbreviation. The hosts took the hides of offerings. Abaye infers the custom of leaving the flask and the hide. -/
namespace Talmud.HidesLeftForTheHost
open Catalog

def paragraph15 : List String := ["והאי", "תנא", "סבר", "לא", "נתחלקה", "ירושלים", "לשבטים", "דתניא", "אין", "משכירים", "בתים", "בירושלים", "מפני", "שאינן", "שלהן", "ר\"א", "(בר", "צדוק)", "אומר", "אף", "לא", "מטות", "לפיכך", "עורות", "קדשים", "בעלי", "אושפיזין", "נוטלין", "אותן", "בזרוע"]
def paragraph16 : List String := ["אמר", "אביי", "ש\"מ", "אורח", "ארעא", "למישבק", "אינש", "גולפא", "ומשכא", "באושפיזיה"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayCharge (ownsIt inJerusalem : Bool) := ownsIt && !inJerusalem
abbrev leftAtTheInn (flask hide : Bool) : Nat := flask.toNat + hide.toNat

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 30).take 2 = ["אמר", "אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-tzadok-unspecified» then decide ((paragraph15.drop 15).take 3 = ["ר\"א", "(בר", "צדוק)"]) else
  false

theorem textualCase (o : Bool) :
    (participant «rabbi-eliezer-b-tzadok-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 8).take 7 = ["אין", "משכירים", "בתים", "בירושלים", "מפני", "שאינן", "שלהן"]) ∧
    (mayCharge o true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (participant «rabbi-eliezer-b-tzadok-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 35).take 5 = ["למישבק", "אינש", "גולפא", "ומשכא", "באושפיזיה"]) ∧
    (leftAtTheInn true true = 2 ∧ leftAtTheInn false false = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HidesLeftForTheHost
