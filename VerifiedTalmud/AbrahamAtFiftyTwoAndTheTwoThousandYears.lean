import VerifiedTalmud.Catalog
/-! 9a:7–8. Count years of the world. The two thousand years of Torah begin when Abraham made souls in Haran at fifty-two, so the first two thousand years end then and Abraham was born fifty-two years earlier. A tradition counts four hundred and forty-eight years, so the Torah was given in the year two thousand four hundred and forty-eight. -/
namespace Talmud.AbrahamAtFiftyTwoAndTheTwoThousandYears
open Catalog

def paragraph7 : List String := ["אלא", "(בראשית", "יב,", "ה)", "מואת", "הנפש", "אשר", "עשו", "בחרן", "וגמירי", "דאברהם", "בההיא", "שעתא", "בר", "חמשין", "ותרתי", "הוה"]
def paragraph8 : List String := ["כמה", "בצרן", "מדתני", "תנא", "ארבע", "מאה", "וארבעים", "ותמניא", "שנין", "הויין", "כי", "מעיינת", "ביה", "מהנפש", "אשר", "עשו", "בחרן", "עד", "מתן", "תורה", "ארבע", "מאה", "וארבעים", "ותמניא", "שנין", "הויין"]

def words : List String := paragraph7 ++ paragraph8
abbrev chaosYears : Nat := 2000
abbrev ageInHaran : Nat := 52
abbrev toSinai : Nat := 448

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 10).take 3 = ["דאברהם", "בההיא", "שעתא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abraham» = true ∧
     (words.drop 13).take 3 = ["בר", "חמשין", "ותרתי"]) ∧
    (n = chaosYears - ageInHaran → n = 1948) := by
  refine ⟨by decide, ?_⟩
  unfold chaosYears ageInHaran
  omega

theorem consequence (n : Nat) :
    (inPassage «abraham» = true ∧
     (words.drop 21).take 6 = ["ארבע", "מאה", "וארבעים", "ותמניא", "שנין", "הויין"]) ∧
    (n = chaosYears + toSinai → n = 2448) := by
  refine ⟨by decide, ?_⟩
  unfold chaosYears toSinai
  omega

end Talmud.AbrahamAtFiftyTwoAndTheTwoThousandYears
