import VerifiedTalmud.Catalog
/-! 23a:3–4. The first flag marks money given by others, the second the slave’s consent. Rabbi Meir holds freedom is a liability to the slave, and one may not act to someone’s detriment in his absence. Money given by the slave himself does not free him, with or without consent, since a slave has no acquisition apart from his master. -/
namespace Talmud.MeirFreedomIsALiability
open Catalog

def paragraph3 : List String := ["וקונה", "את", "עצמו", "בכסף", "כו':", "בכסף", "ע\"י", "אחרים", "אין", "אבל", "לא", "על", "ידי", "עצמו", "במאי", "עסקינן", "אילימא", "שלא", "מדעתו", "מכדי", "שמענא", "ליה", "לר'", "מאיר", "דאמר", "חוב", "הוא", "לעבד", "שיצא", "מיד", "רבו", "לחירות", "ותנינא", "זכין", "לאדם", "שלא", "בפניו", "ואין", "חבין", "לו", "אלא", "בפניו"]
def paragraph4 : List String := ["אלא", "פשיטא", "מדעתו", "והא", "קמשמע", "לן", "על", "ידי", "אחרים", "אין", "על", "ידי", "עצמו", "לא", "אלמא", "אין", "קנין", "לעבד", "בלא", "רבו"]

def words : List String := paragraph3 ++ paragraph4
abbrev freedByMoney (byOthers withConsent : Bool) : Bool := byOthers && withConsent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 2 = ["לר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 8 = ["דאמר", "חוב", "הוא", "לעבד", "שיצא", "מיד", "רבו", "לחירות"]) ∧
    (freedByMoney true false = false ∧ freedByMoney true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 56).take 6 = ["אלמא", "אין", "קנין", "לעבד", "בלא", "רבו"]) ∧
    (freedByMoney false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MeirFreedomIsALiability
