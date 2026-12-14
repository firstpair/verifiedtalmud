import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 75b:14–16. The third flag marks the view of Rav Huna, which Rava supports and which accepts only the quill shape. The ruling is the other case. A quill shape is fit on both views, while a gutter shape is fit only on the ruling. The Ravina who speaks to Mareimar is not linked. -/
namespace Talmud.QuillOrGutter
open Catalog

def paragraph14 : List String := ["אמר", "רבא", "כוותיה", "דרב", "הונא", "מסתברא", "האי", "לא", "שליט", "בה", "אוירא", "והאי", "שליט", "בה", "אוירא", "אי", "משום", "גרידותא", "מידי", "דהוה", "אברזא", "דחביתא"]
def paragraph15 : List String := ["אמר", "ליה", "רבינא", "למרימר", "הכי", "אמר", "מר", "זוטרא", "משמיה", "דרב", "פפא", "הלכתא", "בין", "כקולמוס", "בין", "כמרזב", "כשרה", "מיהו", "מיבעיא", "ליה", "למטה", "מעטרה", "או", "למעלה", "פשיטא", "דלמעלה", "מעטרה", "דאי", "ס\"ד", "למטה", "מעטרה", "אפילו", "נכרת", "הגיד", "נמי", "ורבינא", "לשבושי", "למרימר", "הוא", "דבעי"]
def paragraph16 : List String := ["ההוא", "עובדא", "דהוה", "במתא", "מחסיא", "שפייה", "מר", "בר", "רב", "אשי", "כקולמוס", "ואכשריה", "ההוא", "עובדא", "דהוה", "בפומבדיתא", "איסתתים", "גובתא", "דשכבת", "זרע", "ואפיק", "במקום", "קטנים", "סבר", "רב", "ביבי", "בר", "אביי", "לאכשורי", "אמר", "רב", "פפי", "משום", "דאתו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev fit (likeQuill likeGutter hunaView : Bool) := if hunaView then likeQuill else likeQuill || likeGutter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "כוותיה"]) else
  if p = «rav-huna» then decide ((words.drop 2).take 3 = ["כוותיה", "דרב", "הונא"]) else
  if p = «mareimar» then decide ((words.drop 25).take 2 = ["למרימר", "הכי"]) else
  if p = «mar-zutra» then decide ((words.drop 28).take 3 = ["מר", "זוטרא", "משמיה"]) else
  if p = «rav-pappa» then decide ((words.drop 31).take 3 = ["דרב", "פפא", "הלכתא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 68).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 86).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «rav-pappi» then decide ((words.drop 91).take 3 = ["אמר", "רב", "פפי"]) else
  false

theorem textualCase (q g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 33).take 6 = ["הלכתא", "בין", "כקולמוס", "בין", "כמרזב", "כשרה"]) ∧
    (fit q g false = true ↔ (q = true ∨ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases g <;> decide

theorem consequence (g h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 67).take 7 = ["שפייה", "מר", "בר", "רב", "אשי", "כקולמוס", "ואכשריה"]) ∧
    (fit true g h = true ∧ (fit false true h = true ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases h <;> decide

end Talmud.QuillOrGutter
