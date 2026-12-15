import VerifiedTalmud.Catalog
/-! 49a:5–8. Land quality is graded 3 for superior and 2 for intermediate. The first flag marks an injured party, the second the Temple treasury. Rabbi Akiva says the verse lets injured parties collect from superior land, and by inference the Temple treasury too. An ordinary creditor collects from intermediate land; the Gemara asks why the treasurer should do better than him. -/
namespace Talmud.SuperiorLandForTheInjured
open Catalog

def paragraph5 : List String := ["רע\"א", "לא", "בא", "הכתוב", "אלא", "לגבות", "לניזקין", "מן", "העידית", "וק\"ו", "להקדש"]
def paragraph6 : List String := ["מאי", "ק\"ו", "להקדש", "אילימא", "דנגחיה", "תורא", "דידן", "לתורא", "דהקדש", "(שמות", "כא,", "לה)", "שור", "רעהו", "אמר", "רחמנא", "ולא", "שור", "של", "הקדש"]
def paragraph7 : List String := ["אלא", "לאומר", "הרי", "עלי", "מנה", "לבדק", "הבית", "דאתי", "גזבר", "ושקיל", "מעידית"]
def paragraph8 : List String := ["לא", "יהא", "אלא", "בעל", "חוב", "ובעל", "חוב", "דינו", "בבינונית", "וכ\"ת", "קסבר", "ר\"ע", "בעל", "חוב", "שקיל", "בעידית", "כניזקין", "איכא", "למיפרך", "מה", "לבעל", "חוב", "שכן", "יפה", "כחו", "בניזקין", "תאמר", "בהקדש", "שכן", "הורע", "כחו", "בניזקין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev collectsFrom (injured consecrated : Bool) : Nat := if injured || consecrated then 3 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 52).take 2 = ["קסבר", "ר\"ע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 8 = ["לא", "בא", "הכתוב", "אלא", "לגבות", "לניזקין", "מן", "העידית"]) ∧
    (collectsFrom true c = 3) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 47).take 4 = ["ובעל", "חוב", "דינו", "בבינונית"]) ∧
    (collectsFrom false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuperiorLandForTheInjured
