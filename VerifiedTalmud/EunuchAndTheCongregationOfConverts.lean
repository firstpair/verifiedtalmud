import VerifiedTalmud.Catalog
/-! 79b:9–10. The first flag marks Rabbi Akiva’s rule that those liable for a prohibition are like those liable to karet, the second that the union is prohibited. With his rule, a prohibited union is outside ḥalitza and levirate marriage. The first flag marks a man barred from the congregation, such as a eunuch caused by man, the second a convert wife. Rabbi Akiva holds with Rabbi Yose that converts are not called the congregation, so a eunuch may marry the convert his brother married. -/
namespace Talmud.EunuchAndTheCongregationOfConverts
open Catalog

def paragraph9 : List String := ["גמ׳", "מכדי", "שמעינן", "לר\"ע", "דאמר", "חייבי", "לאוין", "כחייבי", "כריתות", "דמו", "וחייבי", "כריתות", "לאו", "בני", "חליצה", "וייבום", "נינהו"]
def paragraph10 : List String := ["אמר", "ר'", "אמי", "הכא", "במאי", "עסקינן", "כגון", "שנשא", "אחיו", "גיורת", "ור\"ע", "סבר", "לה", "כר'", "יוסי", "דאמר", "קהל", "גרים", "לא", "אקרי", "קהל"]

def words : List String := paragraph9 ++ paragraph10
abbrev yibbumApplies (karetLike prohibited : Bool) : Bool := !(prohibited && karetLike)
abbrev barredFromMarrying (eunuch convert : Bool) : Bool := eunuch && !convert

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["לר\"ע"]) else
  if p = «rabbi-ammi» then decide ((words.drop 18).take 2 = ["ר'", "אמי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 30).take 2 = ["כר'", "יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 7 = ["וחייבי", "כריתות", "לאו", "בני", "חליצה", "וייבום", "נינהו"]) ∧
    (yibbumApplies true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 5 = ["קהל", "גרים", "לא", "אקרי", "קהל"]) ∧
    (barredFromMarrying e true = false ∧ barredFromMarrying true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EunuchAndTheCongregationOfConverts
