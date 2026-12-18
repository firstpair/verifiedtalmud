import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10a:9–10. Egypt is four hundred parasangs square and one sixtieth of Kush. The first flag marks its many waters. -/
namespace Talmud.EgyptAndTheSixtieths
open Catalog

def paragraph9 : List String := ["ת\"ר", "ארץ", "מצרים", "הויא", "ד'", "מאות", "פרסה", "על", "ד'", "מאות", "פרסה", "והוא", "אחד", "מששים", "בכוש", "וכוש", "אחד", "מששים", "בעולם", "ועולם", "א'", "מששים", "בגן", "וגן", "אחד", "מששים", "לעדן", "ועדן", "אחד", "מס'", "לגיהנם", "נמצא", "כל", "העולם", "כולו", "ככיסוי", "קדרה", "לגיהנם", "וי\"א", "גיהנם", "אין", "לה", "שיעור", "וי\"א", "עדן", "אין", "לה", "שיעור"]
def paragraph10 : List String := ["א\"ר", "אושעיא", "מאי", "דכתיב", "(ירמיהו", "נא,", "יג)", "שוכנת", "על", "מים", "רבים", "רבת", "אוצרות", "מי", "גרם", "לבבל", "שיהו", "אוצרותיה", "מליאות", "בר", "הוי", "אומר", "מפני", "ששוכנת", "על", "מים", "רבים", "אמר", "רב", "עתירה", "בבל", "דחצדא", "בלא", "מיטרא", "אמר", "אביי", "נקיטינן", "טובעני", "ולא", "יובשני:"]

def words : List String := paragraph9 ++ paragraph10
abbrev fullStorehouses (manyWaters rain : Bool) := manyWaters || rain

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 75).take 3 = ["אמר", "רב", "עתירה"]) else
  if p = «abaye» then decide ((words.drop 82).take 2 = ["אמר", "אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((paragraph10.drop 0).take 2 = ["א\"ר", "אושעיא"]) else
  if p = «jeremiah» then decide ((paragraph10.drop 4).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (side egypt kush : Nat) :
    (participant «rabbi-oshaya» = true ∧
     participant «jeremiah» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 7 = ["ד'", "מאות", "פרסה", "על", "ד'", "מאות", "פרסה"] ∧
     (words.drop 12).take 3 = ["אחד", "מששים", "בכוש"]) ∧
    (side = 400 → egypt = 400 * side → kush = 60 * egypt → egypt = 160000 ∧ kush = 9600000)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (participant «rabbi-oshaya» = true ∧
     participant «jeremiah» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 77).take 5 = ["עתירה", "בבל", "דחצדא", "בלא", "מיטרא"]) ∧
    (fullStorehouses true r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EgyptAndTheSixtieths
