import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 30b:4–5. The flags mark the wife of a ḥaver and the other litigant present. Rising openly would silence the other party, so he had his attendant throw a duck at him to rise without showing favour. The flags mark the time of the verdict and a litigant. All agree that at the verdict judges sit and litigants stand; Rav Naḥman sat as one untying his shoe. -/
namespace Talmud.RisingForTheScholarsWife
open Catalog

def paragraph4 : List String := ["דביתהו", "דרב", "הונא", "הוה", "לה", "דינא", "קמיה", "דרב", "נחמן", "אמר", "היכי", "נעביד", "אי", "איקום", "מקמה", "מסתתמן", "טענתיה", "דבעל", "דינא", "לא", "איקום", "מקמה", "אשת", "חבר", "הרי", "היא", "כחבר", "א\"ל", "לשמעיה", "צא", "ואפרח", "עלי", "בר", "אווזא", "ושדי", "עלוואי", "ואיקום"]
def paragraph5 : List String := ["והאמר", "מר", "מחלוקת", "בשעת", "משא", "ומתן", "אבל", "בשעת", "גמר", "דין", "דברי", "הכל", "דיינים", "בישיבה", "ובעלי", "דינין", "בעמידה", "דיתיב", "כמאן", "דשרי", "מסאניה", "ואמר", "איש", "פלוני", "אתה", "זכאי", "איש", "פלוני", "אתה", "חייב"]

def words : List String := paragraph4 ++ paragraph5
abbrev riseOpenly (wifeOfHaver opponentPresent : Bool) := wifeOfHaver && !opponentPresent
abbrev stands (verdictTime litigant : Bool) := verdictTime && litigant

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["דרב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 2 = ["דרב", "נחמן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hova-wife-of-rav-huna» then decide ((paragraph4.drop 0).take 3 = ["דביתהו", "דרב", "הונא"]) else
  false

theorem textualCase (w : Bool) :
    (participant «hova-wife-of-rav-huna» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 5 = ["אשת", "חבר", "הרי", "היא", "כחבר"]) ∧
    (riseOpenly true false = true ∧ riseOpenly w true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (participant «hova-wife-of-rav-huna» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 49).take 5 = ["דיינים", "בישיבה", "ובעלי", "דינין", "בעמידה"]) ∧
    (stands true true = true ∧ stands v false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RisingForTheScholarsWife
