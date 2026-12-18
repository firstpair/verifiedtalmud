import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 23a:6–8. Abaye infers a strap fitted to each person’s back, so n differing people need n straps. Rava’s adjustable loop needs one. The total of thirty-nine comes from the Mishnah and is not stated in this paragraph. -/
namespace Talmud.StrapAdjustment
open Catalog

def paragraph6 : List String := ["ושתי", "רצועות", "וכו':", "תנא", "של", "חמור", "כדדריש", "ההוא", "גלילאה", "עליה", "דרב", "חסדא", "(ישעיהו", "א,", "ג)", "ידע", "שור", "קונהו", "וחמור", "אבוס", "בעליו", "ישראל", "לא", "ידע", "וגו'", "אמר", "הקב\"ה", "יבא", "מי", "שמכיר", "אבוס", "בעליו", "ויפרע", "ממי", "שאינו", "מכיר", "אבוס", "בעליו:"]
def paragraph7 : List String := ["ידה", "טפח", "וכו':", "אמר", "אביי", "שמע", "מינה", "כל", "חד", "וחד", "לפום", "גביה", "עבדינן", "ליה", "אמר", "ליה", "רבא", "אם", "כן", "נפיש", "להו", "רצועות", "טובא", "אלא", "אמר", "רבא", "אבקתא", "אית", "ליה", "כי", "בעי", "מיקטר", "ביה", "כי", "בעי", "מרפה", "בה:"]
def paragraph8 : List String := ["מלקין", "אותו", "וכו'", "מנא", "הני", "מילי", "אמר", "רב", "כהנא", "דאמר", "קרא", "(דברים", "כה,", "ב)", "והפילו", "השופט", "והכהו", "לפניו", "כדי", "רשעתו", "במספר", "רשעה", "אחת", "מלפניו", "שתי", "רשעיות", "מאחריו:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 11).take 1 = ["חסדא"]) else
  if p = «abaye» then decide ((words.drop 42).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 54).take 1 = ["רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph6.drop 12).take 1 = ["(ישעיהו"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph8.drop 7).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (n : Nat) :
    (participant «isaiah» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 55).take 6 = ["אם", "כן", "נפיש", "להו", "רצועות", "טובא"]) ∧
    (2 ≤ n → 1 < n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f b : Nat) :
    (participant «isaiah» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 96).take 6 = ["רשעה", "אחת", "מלפניו", "שתי", "רשעיות", "מאחריו:"]) ∧
    (f + b = 39 → b = 2 * f → f = 13 ∧ b = 26)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StrapAdjustment
