import VerifiedTalmud.Catalog
/-! 70b:7–8. The first flag marks a company made up wholly of idlers. Being engaged in a mitzva, he is not drawn after it. -/
namespace Talmud.CompanyOfIdlers
open Catalog

def paragraph7 : List String := ["אכל", "בחבורת", "מצוה:", "אמר", "רבי", "אבהו", "אינו", "חייב", "עד", "שיאכל", "בחבורה", "שכולה", "סריקין"]
def paragraph8 : List String := ["והאנן", "תנן", "אכל", "בחבורת", "מצוה", "אינו", "נעשה", "בן", "סורר", "ומורה", "טעמא", "דמצוה", "הא", "לאו", "מצוה", "אע\"ג", "דלאו", "כולה", "סריקין", "הא", "קמ\"ל", "דאע\"ג", "דכולה", "סריקין", "כיון", "דבמצוה", "קא", "עסיק", "לא", "מימשיך:"]

def words : List String := paragraph7 ++ paragraph8
abbrev liable (allIdlers forMitzva : Bool) := allIdlers && !forMitzva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 4).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 7 = ["אינו", "חייב", "עד", "שיאכל", "בחבורה", "שכולה", "סריקין"]) ∧
    (liable a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 37).take 6 = ["כיון", "דבמצוה", "קא", "עסיק", "לא", "מימשיך:"]) ∧
    (liable a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CompanyOfIdlers
