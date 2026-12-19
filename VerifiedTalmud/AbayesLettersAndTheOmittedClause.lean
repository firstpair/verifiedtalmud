import VerifiedTalmud.Catalog
/-! 85b:12–14. Test the actual endings of the first two words. The first prints two yods before the final nun, the second three. The text also prescribes long vavs and avoids the spelling that could be parsed as a negation. Letter height is outside the string model. Rava’s wording in 85b:15 is challenged as incomplete in the reply. In a model where only a complete sample necessarily quotes every requirement, absence is compatible with either answer. -/
namespace Talmud.AbayesLettersAndTheOmittedClause
open Catalog

def paragraph12 : List String := ["דיתיהויין", "דיתיצבייין", "תלתא", "תלתא", "יודי\"ן", "דמשמע", "תהויין", "ותצביין", "ולורכיה", "לוי\"ו", "דתירוכין", "ולוי\"ו", "דשבוקין", "דמשמע", "תריכין", "ושביקין"]
def paragraph13 : List String := ["ולורכיה", "לוי\"ו", "דכדו", "דמשמע", "וכדי", "ולא", "ליכתוב", "לאיתנסבא", "דמשמע", "לא", "יתנסבא", "אלא", "להתנסבא"]
def paragraph14 : List String := ["איבעיא", "להו", "בעינן", "ודן", "או", "לא", "בעינן", "ודן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
def context85bp10 : List String := ["אמר", "אביי", "האי", "מאן", "דכתב", "גיטא", "לא", "לכתוב", "ודין", "דמשמע", "ודין", "אלא", "ודן"]
def context85bp15 : List String := ["תא", "שמע", "דאתקין", "רבא", "בגיטי", "איך", "פלניא", "בר", "פלניא", "פטר", "ותריך", "ית", "פלוניתא", "אינתתיה", "דהות", "אינתתיה", "מן", "קדם", "דנא", "מיומא", "דנן", "ולעלם", "ואילו", "ודן", "לא", "קאמר"]
def context85bp16 : List String := ["ולטעמיך", "כולהו", "מי", "קאמר", "אלא", "בעינן", "הכא", "נמי", "בעינן:"]
def threeBeforeNun (s : String) := s.toList.reverse.take 4 == "ייין".toList.reverse
def quoted (complete required : Bool) := complete && required
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context85bp10.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context85bp15.drop 2).take 2 = ["דאתקין", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["דיתיהויין", "דיתיצבייין", "תלתא", "תלתא", "יודי\"ן"] ∧
     (words.drop 8).take 5 = ["ולורכיה", "לוי\"ו", "דתירוכין", "ולוי\"ו", "דשבוקין"] ∧
     (words.drop 16).take 3 = ["ולורכיה", "לוי\"ו", "דכדו"] ∧
     (words.drop 23).take 1 = ["לאיתנסבא"] ∧
     (words.drop 27).take 2 = ["אלא", "להתנסבא"]) ∧
    (threeBeforeNun (words[0]?.getD "") = false ∧ threeBeforeNun (words[1]?.getD "") = true ∧ ("לא" ++ "יתנסבא" = "לאיתנסבא") ∧ "להתנסבא".toList.take 2 ≠ "לא".toList) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (needed : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 29).take 8 = ["איבעיא", "להו", "בעינן", "ודן", "או", "לא", "בעינן", "ודן"]) ∧
    (((context85bp15.drop 22).take 4 = ["ואילו", "ודן", "לא", "קאמר"] ∧ (context85bp16.drop 1).take 3 = ["כולהו", "מי", "קאמר"]) ∧ (quoted false needed = false ∧ (quoted true needed = false ↔ needed = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases needed <;> decide

end Talmud.AbayesLettersAndTheOmittedClause
