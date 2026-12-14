import VerifiedTalmud.Catalog
/-! 10a:5–8. The first flag says he consecrated it himself and the second that it atones for him. The added fifth follows the one who consecrated and substitution follows the one atoned for. -/
namespace Talmud.ConsecratorAndAtoned
open Catalog

def paragraph5 : List String := ["ועוד", "דאמר", "רב", "נחמן", "אמר", "רב", "הונא", "תנא", "(במדבר", "ו,", "כא)", "קרבנו", "לה'", "על", "נזרו", "מלבד", "אשר", "תשיג", "ידו", "וכי", "נזיר", "נידון", "בהשג", "יד", "הא", "כיצד", "קרבנו", "לה'", "על", "נזרו", "שהפריש", "משלו", "מלבד", "אשר", "תשיג", "ידו", "שהפרישו", "לו", "אחרים"]
def paragraph6 : List String := ["למאי", "הילכתא", "אילימא", "לענין", "כפרה", "פשיטא", "דמכפר", "ליה", "אלא", "לענין", "תמורה", "והכי", "קאמר", "אף", "כשהפרישו", "לו", "אחרים", "עושה", "תמורה", "שמע", "מינה", "בתר", "מתכפר", "אזלינן"]
def paragraph7 : List String := ["לא", "לענין", "תמורה", "ודקא", "קשיא", "לך", "מתנה", "דקא", "יהבין", "ליה", "אי", "לאו", "דרבי", "רחמנא", "(במדבר", "ו,", "כא)", "מלבד", "אשר", "תשיג", "ידו", "הוה", "אמינא", "גזירת", "הכתוב", "הוא", "קרבנו", "מדידיה", "הוא", "דמכפר", "מדאחרים", "לא", "קמ\"ל"]
def paragraph8 : List String := ["מאי", "הוי", "עלה", "תא", "שמע", "דאמר", "ר'", "אבהו", "אמר", "רבי", "יוחנן", "מקדיש", "מוסיף", "חומש", "ומתכפר", "עושה", "תמורה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev addsFifth (consecrator _atoned : Bool) := consecrator
abbrev makesSubstitute (_consecrator atoned : Bool) := atoned

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 3 = ["דאמר", "רב", "נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 103).take 2 = ["אבהו", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 105).take 3 = ["רבי", "יוחנן", "מקדיש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 3 = ["שהפרישו", "לו", "אחרים"]) ∧
    (makesSubstitute c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 107).take 6 = ["מקדיש", "מוסיף", "חומש", "ומתכפר", "עושה", "תמורה"]) ∧
    (addsFifth c a = c ∧ makesSubstitute c a = a) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.ConsecratorAndAtoned
