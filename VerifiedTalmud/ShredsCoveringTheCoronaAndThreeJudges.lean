import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 47b:12–14. The corona is measured in tenths of its height. Rabbi Yirmeya bar Abba reports Rav that the invalidating flesh covers most of the height of the corona, so more than half invalidates and half does not. The flag says Rabbi Yoḥanan’s correction of the baraita is applied. The baraita says two, but Rabbi Yoḥanan holds that a convert requires three and told the reciter to teach three. -/
namespace Talmud.ShredsCoveringTheCoronaAndThreeJudges
open Catalog

def paragraph12 : List String := ["נשתיירו", "בו", "ציצין", "המעכבין", "המילה", "וכו':", "כדתנן", "אלו", "הן", "ציצין", "המעכבין", "המילה", "בשר", "החופה", "את", "רוב", "העטרה", "ואינו", "אוכל", "בתרומה", "וא\"ר", "ירמיה", "בר", "אבא", "אמר", "רב", "בשר", "החופה", "רוב", "גובהה", "של", "עטרה:"]
def paragraph13 : List String := ["נתרפא", "מטבילין", "אותו", "מיד:", "נתרפא", "אין", "לא", "נתרפא", "לא", "מאי", "טעמא", "משום", "דמיא", "מרזו", "מכה:"]
def paragraph14 : List String := ["ושני", "ת\"ח", "עומדים", "על", "גביו:", "והא", "א\"ר", "חייא", "א\"ר", "יוחנן", "גר", "צריך", "שלשה", "הא", "א\"ר", "יוחנן", "לתנא", "תני", "שלשה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev invalidating (coveredTenths : Nat) : Bool := decide (coveredTenths > 5)
abbrev judgesNeeded (yohanansCorrection : Bool) : Nat := if yohanansCorrection then 3 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 21).take 5 = ["ירמיה", "בר", "אבא", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 24).take 3 = ["אמר", "רב", "בשר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 56).take 4 = ["יוחנן", "גר", "צריך", "שלשה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((paragraph14.drop 6).take 2 = ["א\"ר", "חייא"]) else
  false

theorem textualCase  :
    (participant «rabbi-chiyya» = true) ∧
    ((inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 4 = ["בשר", "החופה", "רוב", "גובהה"]) ∧
    (invalidating 6 = true ∧ invalidating 5 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-chiyya» = true) ∧
    ((inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 3 = ["גר", "צריך", "שלשה"]) ∧
    (judgesNeeded true = judgesNeeded false + 1 ∧ judgesNeeded true = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShredsCoveringTheCoronaAndThreeJudges
