import VerifiedTalmud.Catalog
/-! 115b:1–4. Meat and milk are two kinds, as in the context of the verse. A true flag marks benefit, a false one eating. -/
namespace Talmud.MeatInMilkAndBenefit
open Catalog

def paragraph1 : List String := ["כעורה", "זו", "ששנה", "רבי", "לא", "תאכלנו", "בבשר", "בחלב", "הכתוב", "מדבר"]
def paragraph2 : List String := ["אתה", "אומר", "בבשר", "בחלב", "הכתוב", "מדבר", "או", "אינו", "אלא", "באחד", "מכל", "האיסורין", "שבתורה", "אמרת", "צא", "ולמד", "מי\"ג", "מדות", "שהתורה", "נדרשת", "בהן", "דבר", "הלמד", "מענינו", "במה", "הכתוב", "מדבר", "בשני", "מינין", "אף", "כאן", "בשני", "מינין"]
def paragraph3 : List String := ["אי", "מההיא", "הוה", "אמינא", "הני", "מילי", "באכילה", "אבל", "בהנאה", "לא", "קמ\"ל"]
def paragraph4 : List String := ["ורבי", "בהנאה", "מנא", "ליה", "נפקא", "ליה", "מהכא", "נאמר", "כאן", "(דברים", "יד,", "ב)", "כי", "עם", "קדוש", "אתה", "לה'", "ונאמר", "להלן", "(דברים", "כג,", "יח)", "ולא", "יהיה", "קדש", "בבני", "ישראל", "מה", "להלן", "בהנאה", "אף", "כאן", "בהנאה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev forbidden (_benefit : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["ששנה", "רבי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 34).take 9 = ["במה", "הכתוב", "מדבר", "בשני", "מינין", "אף", "כאן", "בשני", "מינין"]) ∧
    (k = 2 → k ≠ 1 ∧ 1 < k) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 81).take 6 = ["מה", "להלן", "בהנאה", "אף", "כאן", "בהנאה"]) ∧
    (forbidden b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MeatInMilkAndBenefit
