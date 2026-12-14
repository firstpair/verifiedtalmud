import VerifiedTalmud.Catalog
/-! 81a:7–10. Either a husband in town or a door open to the public domain removes it. Plain Rabba is taken as Rabba bar Naḥmani. Rav Bivi and Rav Kahana have namesakes and are not linked. Rav Kahana is concerned when the men are inside and the baraita when they are outside. Abaye is stringent both ways, and Abaye and Rava set up barriers. -/
namespace Talmud.SeclusionSafeguards
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "בעלה", "בעיר", "אין", "חוששין", "משום", "ייחוד", "אמר", "רב", "יוסף", "פתח", "פתוח", "לרשות", "הרבים", "אין", "חוששין", "משום", "ייחוד", "רב", "ביבי", "איקלע", "לבי", "רב", "יוסף", "בתר", "דכרך", "ריפתא", "אמר", "להו", "שקולי", "דרגא", "מתותי", "ביבי", "והא", "אמר", "רבה", "בעלה", "בעיר", "אין", "חוששין", "משום", "ייחוד", "שאני", "רב", "ביבי", "דשושבינתיה", "הואי", "וגייסא", "ביה"]
def paragraph8 : List String := ["אמר", "רב", "כהנא", "אנשים", "מבחוץ", "ונשים", "מבפנים", "אין", "חוששין", "משום", "ייחוד", "אנשים", "מבפנים", "ונשים", "מבחוץ", "חוששין", "משום", "ייחוד"]
def paragraph9 : List String := ["במתניתא", "תנא", "איפכא", "אמר", "אביי", "השתא", "דאמר", "רב", "כהנא", "הכי", "ותנא", "מתניתא", "איפכא", "אנא", "נעביד", "לחומרא"]
def paragraph10 : List String := ["אביי", "דייר", "גולפי", "רבא", "דייר", "קנה", "אמר", "אבין", "סקבא", "דשתא", "ריגלא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev concern (husbandInTown doorOpen : Bool) := !husbandInTown && !doorOpen
abbrev roomConcern (followsBaraita menOutside : Bool) := followsBaraita == menOutside

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "בעלה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 71).take 3 = ["אמר", "אביי", "השתא"]) else
  if p = «rava» then decide ((words.drop 87).take 2 = ["רבא", "דייר"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["בעלה", "בעיר", "אין", "חוששין", "משום", "ייחוד"] ∧
     (words.drop 11).take 8 = ["פתח", "פתוח", "לרשות", "הרבים", "אין", "חוששין", "משום", "ייחוד"]) ∧
    (concern h d = true ↔ h = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 81).take 3 = ["אנא", "נעביד", "לחומרא"]) ∧
    ((roomConcern false m || roomConcern true m) = true ∧ roomConcern false m = !roomConcern true m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SeclusionSafeguards
