import VerifiedTalmud.Catalog
/-! 114b:30–31. The flags record an outcry at night and a visible break-in. Either report describes a sufficient setting for a rumour of theft. The second report in Rav’s name adds a tunnel into the house and guests leaving with bundles. The model treats the two reports as alternatives. -/
namespace Talmud.TheftRumourCase
open Catalog

def paragraph30 : List String := ["א\"ר", "יהודה", "אמר", "רב", "כגון", "שבאו", "בני", "אדם", "בתוך", "ביתו", "ועמד", "והפגין", "בלילה", "ואמר", "נגנבו", "כליי", "כ\"ש", "עילא", "מצא"]
def paragraph31 : List String := ["רב", "כהנא", "מסיים", "בה", "משמיה", "דרב", "כגון", "שהיתה", "מחתרת", "חתורה", "בתוך", "ביתו", "ובני", "אדם", "שלנו", "בתוך", "ביתו", "יצאו", "ואנבורקראות", "של", "כלים", "על", "כתפיהם", "והכל", "אומרים", "נגנבו", "כליו", "של", "פלוני"]

def words : List String := paragraph30 ++ paragraph31
abbrev established (outcry breakIn : Bool) := outcry || breakIn

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 23).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 6 = ["ועמד", "והפגין", "בלילה", "ואמר", "נגנבו", "כליי"]) ∧
    (established true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 26).take 5 = ["שהיתה", "מחתרת", "חתורה", "בתוך", "ביתו"] ∧
     (words.drop 42).take 6 = ["והכל", "אומרים", "נגנבו", "כליו", "של", "פלוני"]) ∧
    (established o b = false ↔ o = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

end Talmud.TheftRumourCase
