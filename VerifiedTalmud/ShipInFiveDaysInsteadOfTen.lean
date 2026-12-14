import VerifiedTalmud.Catalog
/-! 51b:8–9. The first flag says they returned to Egypt, the second that the Torah forbade that path. “You shall no longer return that way” makes the return punishable. A ship that should take ten days came in five with the wind, twice as fast as expected; reading the verse, he fell upon them. -/
namespace Talmud.ShipInFiveDaysInsteadOfTen
open Catalog

def paragraph8 : List String := ["אמר", "אביי", "וכולהו", "קטלינהו", "אלכסנדרוס", "מוקדן", "מ\"ט", "איענשו", "משום", "דעברי", "אהאי", "קרא", "(דברים", "יז,", "טז)", "לא", "תוסיפון", "לשוב", "בדרך", "הזה", "עוד", "ואינהו", "הדור", "אתו"]
def paragraph9 : List String := ["כי", "אתא", "אשכחינהו", "דהוו", "קרו", "בסיפרא", "(דברים", "כח,", "מט)", "ישא", "ה'", "עליך", "גוי", "מרחוק", "אמר", "מכדי", "ההוא", "גברא", "בעי", "למיתי", "ספינתא", "בעשרה", "יומי", "דליה", "זיקא", "ואתי", "ספינתא", "בחמשא", "יומי", "נפל", "עלייהו", "וקטלינהו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev punishable (returnedToEgypt forbiddenPath : Bool) := returnedToEgypt && forbiddenPath
abbrev expectedDays : Nat := 10
abbrev actualDays : Nat := 5

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "וכולהו"]) else
  if p = «alexander» then decide ((words.drop 4).take 2 = ["אלכסנדרוס", "מוקדן"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «alexander» = true ∧
     (words.drop 15).take 6 = ["לא", "תוסיפון", "לשוב", "בדרך", "הזה", "עוד"]) ∧
    (punishable r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «alexander» = true ∧
     (words.drop 42).take 5 = ["בעי", "למיתי", "ספינתא", "בעשרה", "יומי"]) ∧
    (expectedDays = 2 * actualDays ∧ actualDays < expectedDays) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShipInFiveDaysInsteadOfTen
