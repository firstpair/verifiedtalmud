import VerifiedTalmud.Catalog
/-! 6a:14–15. The first flag marks those halls, the second the future time: then the officers of Judah will teach Torah there. Some say kings were raised there, some say kings were appointed from there; either makes it one. -/
namespace Talmud.LeshemAndEkronAreCaesarea
open Catalog

def paragraph14 : List String := ["ונשאר", "גם", "הוא", "לאלהינו", "אלו", "בתי", "כנסיות", "ובתי", "מדרשות", "שבאדום", "(זכריה", "ט,", "ז)", "והיה", "כאלוף", "ביהודה", "ועקרון", "כיבוסי", "אלו", "תראטריות", "וקרקסיות", "שבאדום", "שעתידין", "שרי", "יהודה", "ללמד", "בהן", "תורה", "ברבים"]
def paragraph15 : List String := ["אמר", "רבי", "יצחק", "לשם", "זו", "פמייס", "עקרון", "תעקר", "זו", "קסרי", "בת", "אדום", "שהיא", "היתה", "מטרופולין", "של", "מלכים", "איכא", "דאמרי", "דמרבי", "בה", "מלכי", "ואיכא", "דאמרי", "דמוקמי", "מינה", "מלכי"]

def words : List String := paragraph14 ++ paragraph15
abbrev teachHere (inEdomHall futureTime : Bool) : Bool := inEdomHall && futureTime
abbrev metropolis (raisedKings appointedKings : Bool) : Bool := raisedKings || appointedKings

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 31).take 1 = ["יצחק"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 22).take 7 = ["שעתידין", "שרי", "יהודה", "ללמד", "בהן", "תורה", "ברבים"]) ∧
    (teachHere h f = true ↔ h = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (r a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 46).take 10 = ["איכא", "דאמרי", "דמרבי", "בה", "מלכי", "ואיכא", "דאמרי", "דמוקמי", "מינה", "מלכי"]) ∧
    (metropolis r a = true ↔ r = true ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

end Talmud.LeshemAndEkronAreCaesarea
