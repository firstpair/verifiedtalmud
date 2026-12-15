import VerifiedTalmud.Catalog
/-! 21a:6–8. If he wrote her a bill, put it in his courtyard and wrote her a deed of gift for the courtyard, she acquires the courtyard and is divorced by the bill in it. The first flag is that the bill lies in his property; the second that the property is given to her. Had he taught only the courtyard, one might decree against a bound slave because of an unbound one, who walks away; Rava teaches that the bill on a bound slave given to her divorces her. The first flag is that the slave is bound; the second that he is given to her. -/
namespace Talmud.GiftOfTheCourtyardWithTheBill
open Catalog

def paragraph6 : List String := ["ואמר", "רבא", "כתב", "לה", "גט", "ונתנו", "בחצרו", "וכתב", "לה", "שטר", "מתנה", "עליו", "קנאתהו", "ומתגרשת", "בו"]
def paragraph7 : List String := ["וצריכא", "דאי", "אשמעינן", "עבד", "הוה", "אמינא", "דוקא", "עבד", "אבל", "חצר", "ליגזר", "משום", "חצרה", "הבאה", "לאחר", "מכאן"]
def paragraph8 : List String := ["ואי", "אשמעינן", "חצר", "ה\"א", "דוקא", "חצר", "אבל", "עבד", "ליגזר", "כפות", "אטו", "שאינו", "כפות", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev divorced (billInHisProperty propertyGiven : Bool) := billInHisProperty && propertyGiven
abbrev slaveHolds (bound handed : Bool) := bound && handed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["קנאתהו", "ומתגרשת", "בו"]) ∧
    (divorced true g = g ∧ divorced false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 39).take 5 = ["ליגזר", "כפות", "אטו", "שאינו", "כפות"]) ∧
    (slaveHolds b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GiftOfTheCourtyardWithTheBill
