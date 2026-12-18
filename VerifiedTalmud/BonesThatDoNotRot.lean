import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 152b:9–11. The first flag marks a righteous person, the second envy in the heart. Rav Naḥman had cited Rav Mari that the righteous turn to dust; the verse from Proverbs makes envy the test. Rav Mari has namesakes and is not named. The first flag records that Rav Naḥman felt substance in him, the second that the graves have been opened. The verse from Ezekiel makes only the second count. -/
namespace Talmud.BonesThatDoNotRot
open Catalog

def paragraph9 : List String := ["הנהו", "קפולאי", "דהוו", "קפלי", "בארעא", "דרב", "נחמן)", "נחר", "בהו", "רב", "אחאי", "בר", "יאשיה", "אתו", "ואמרו", "ליה", "לרב", "נחמן", "נחר", "בן", "גברא", "אתא", "ואמר", "ליה", "מאן", "ניהו", "מר", "אמר", "ליה", "אנא", "אחאי", "בר", "יאשיה", "א\"ל", "ולאו", "אמר", "רב", "מרי", "עתידי", "צדיקי", "דהוו", "עפרא", "א\"ל", "ומני", "מרי", "דלא", "ידענא", "ליה", "א\"ל", "והא", "קרא", "כתיב", "וישוב", "העפר", "על", "הארץ", "כשהיה"]
def paragraph10 : List String := ["אמר", "ליה", "דאקרייך", "קהלת", "לא", "אקרייך", "משלי", "דכתיב", "(משלי", "יד,", "ל)", "ורקב", "עצמות", "קנאה", "כל", "מי", "שיש", "לו", "קנאה", "בלבו", "עצמותיו", "מרקיבים", "כל", "שאין", "לו", "קנאה", "בלבו", "אין", "עצמותיו", "מרקיבים"]
def paragraph11 : List String := ["גששיה", "חזייה", "דאית", "ביה", "מששא", "אמר", "ליה", "ליקום", "מר", "לגוויה", "דביתא", "אמר", "ליה", "גלית", "אדעתך", "דאפילו", "נביאי", "לא", "קרית", "דכתיב", "(יחזקאל", "לז,", "יג)", "וידעתם", "כי", "אני", "ה'", "בפתחי", "את", "קברותיכם"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev bonesRot (righteous envy : Bool) := envy
abbrev mayRise (hasSubstance gravesOpened : Bool) := gravesOpened

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 4 = ["ואמרו", "ליה", "לרב", "נחמן"]) else
  if p = «rabbi-achai-b-yoshiah» then decide ((words.drop 29).take 4 = ["אנא", "אחאי", "בר", "יאשיה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((paragraph9.drop 34).take 4 = ["ולאו", "אמר", "רב", "מרי"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rav-mari-b-rachel» = true) ∧
    ((inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 79).take 8 = ["כל", "שאין", "לו", "קנאה", "בלבו", "אין", "עצמותיו", "מרקיבים"]) ∧
    (bonesRot r false = false ∧ bonesRot r true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (participant «rav-mari-b-rachel» = true) ∧
    ((inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 87).take 5 = ["גששיה", "חזייה", "דאית", "ביה", "מששא"]) ∧
    (mayRise s false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BonesThatDoNotRot
