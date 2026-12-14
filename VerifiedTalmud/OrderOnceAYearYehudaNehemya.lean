import VerifiedTalmud.Catalog
/-! 60b:1–3. The flags mark Rabbi Nehemya’s view, a rite inside the Holy of Holies, the white garments, and pouring the remainder of the blood. Rabbi Yehuda limits the rule to rites inside in white garments. He extends the rule to rites outside in white garments but excludes the remainder of the blood, which does not hold back atonement. -/
namespace Talmud.OrderOnceAYearYehudaNehemya
open Catalog

def paragraph1 : List String := ["רבי", "יהודה", "סבר", "מקום", "שמתכפרין", "בו", "פעם", "אחת", "בשנה", "ור'", "נחמיה", "סבר", "דברים", "המתכפרין", "בהן", "פעם", "אחת", "בשנה"]
def paragraph2 : List String := ["אטו", "לר'", "יהודה", "מקום", "כתיב", "אלא", "היינו", "טעמיה", "דרבי", "יהודה", "כתיב", "זאת", "וכתיב", "אחת", "חד", "למעוטי", "בגדי", "לבן", "מבחוץ", "וחד", "למעוטי", "בגדי", "זהב"]
def paragraph3 : List String := ["ור'", "נחמיה", "חד", "למעוטי", "בגדי", "זהב", "וחד", "למעוטי", "שירים", "דלא", "מעכבי", "ור'", "יהודה", "אי", "מעכבי", "מעכבי", "ואי", "לא", "מעכבי", "לא", "מעכבי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev orderEssential (nehemya inside whiteGarments remainder : Bool) := whiteGarments && !(nehemya && remainder) && (inside || nehemya)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 9).take 2 = ["ור'", "נחמיה"]) else
  false

theorem textualCase (w r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 32).take 5 = ["חד", "למעוטי", "בגדי", "לבן", "מבחוץ"]) ∧
    (orderEssential false false w r = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 47).take 5 = ["וחד", "למעוטי", "שירים", "דלא", "מעכבי"]) ∧
    (orderEssential true i true true = false ∧ orderEssential true false true false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OrderOnceAYearYehudaNehemya
