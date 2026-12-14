import VerifiedTalmud.Catalog
/-! 102b:12–13. In Isaiah 58:11 Rabbi Elazar calls this the best of blessings and Rava explains it as strengthening the bones, so there the root means strengthening. The first flag marks the bones verse; the second the words “from on his foot”. Rabbi Elazar speaking with Rava is taken to be the Amora Rabbi Elazar ben Pedat. Had strengthening been meant, the Torah would have written “on the upper part of his foot”; “from on his foot” shows that ḥalitza is removal. -/
namespace Talmud.StrengthenOrRemoveFromOnHisFoot
open Catalog

def paragraph12 : List String := ["אלא", "הא", "דכתיב", "(ישעיהו", "נח,", "יא)", "ועצמותיך", "יחליץ", "ואמר", "רבי", "אלעזר", "זו", "מעולה", "שבברכות", "ואמר", "רבא", "זרוזי", "גרמי", "אין", "משמע", "הכי", "ומשמע", "הכי", "דהכא", "אי", "ס\"ד", "זרוזי", "הוא", "א\"כ", "לכתוב", "רחמנא", "וחלצה", "נעלו", "ברגלו"]
def paragraph13 : List String := ["אי", "כתב", "רחמנא", "ברגלו", "ה\"א", "ברגלו", "אין", "בשוקו", "לא", "כתב", "רחמנא", "מעל", "רגלו", "דאפילו", "בשוקו", "א\"כ", "לכתוב", "רחמנא", "במעל", "רגלו", "מאי", "מעל", "רגלו", "ש\"מ", "מישלף", "הוא"]

def words : List String := paragraph12 ++ paragraph13
abbrev strengthening (boneVerse fromOnFoot : Bool) := boneVerse || !fromOnFoot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 3 = ["ואמר", "רבי", "אלעזר"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 8 = ["ועצמותיך", "יחליץ", "ואמר", "רבי", "אלעזר", "זו", "מעולה", "שבברכות"]) ∧
    (strengthening true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 54).take 6 = ["מאי", "מעל", "רגלו", "ש\"מ", "מישלף", "הוא"]) ∧
    (strengthening false true = false ∧ strengthening b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.StrengthenOrRemoveFromOnHisFoot
