import VerifiedTalmud.Catalog
/-! 56b:7–8. To forbid it even if slaughtered after the verdict. The flags mark eating, benefit, and slaughter after the verdict. Shimon ben Zoma: as one says a man went out clear of his property, with no benefit from it. The flag marks eating; benefit alone is already forbidden. -/
namespace Talmud.TheOwnerOfTheOxIsClear
open Catalog

def paragraph7 : List String := ["שור", "הנסקל", "מנין", "דתניא", "ממשמע", "שנאמר", "(שמות", "כא,", "כח)", "סקול", "יסקל", "השור", "איני", "יודע", "שנבילה", "היא", "ונבילה", "אסורה", "באכילה", "מה", "ת\"ל", "לא", "יאכל", "את", "בשרו", "מגיד", "לך", "שאם", "שחטו", "לאחר", "שנגמר", "דינו", "אסור", "באכילה"]
def paragraph8 : List String := ["בהנאה", "מנין", "ת\"ל", "(שמות", "כא,", "כח)", "ובעל", "השור", "נקי", "מאי", "משמע", "שמעון", "בן", "זומא", "אומר", "כאדם", "שאומר", "לחבירו", "יצא", "פלוני", "נקי", "מנכסיו", "ואין", "לו", "בהם", "הנאה", "של", "כלום"]

def words : List String := paragraph7 ++ paragraph8
abbrev oxForbidden (eating benefit slaughteredAfterVerdict : Bool) := slaughteredAfterVerdict && (eating || benefit)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-zoma» then decide ((words.drop 46).take 2 = ["בן", "זומא"]) else
  false

theorem textualCase (e b : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 25).take 9 = ["מגיד", "לך", "שאם", "שחטו", "לאחר", "שנגמר", "דינו", "אסור", "באכילה"]) ∧
    (oxForbidden true b true = true ∧ oxForbidden e b false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 52).take 10 = ["יצא", "פלוני", "נקי", "מנכסיו", "ואין", "לו", "בהם", "הנאה", "של", "כלום"]) ∧
    (oxForbidden e true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheOwnerOfTheOxIsClear
