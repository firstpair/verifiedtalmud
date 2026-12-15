import VerifiedTalmud.Catalog
/-! 88b:20–22. Abaye concludes that in the rainy season, when all gutters flow anyway, one may pour any amount, even a kor or two. The first flag marks a receptacle filled before Shabbat, the second a pit, basin or tub. Into these one pours on Shabbat even if they were already full. -/
namespace Talmud.EvenAKorInTheRainySeason
open Catalog

def paragraph20 : List String := ["אמר", "אביי", "הלכך", "אפילו", "כור", "ואפילו", "כוריים:"]
def paragraph21 : List String := ["וכן", "שתי", "דיוטאות", "זו", "כנגד", "זו:", "אמר", "רבא", "אפילו", "עירבו"]
def paragraph22 : List String := ["אמר", "(ליה)", "אביי", "מאי", "טעמא", "אילימא", "משום", "נפישא", "דמיא", "והתניא", "אחת", "לי", "עוקה", "ואחת", "לי", "גיסטרא", "בריכה", "ועריבה", "אף", "על", "פי", "שנתמלאו", "מים", "מערב", "שבת", "שופכין", "לתוכן", "מים", "בשבת"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev mayPour (rainySeason : Bool) (kor : Nat) : Bool := rainySeason || decide (kor = 0)
abbrev pourInto (filledBefore isReceptacle : Bool) : Bool := isReceptacle || !filledBefore

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["הלכך", "אפילו", "כור", "ואפילו", "כוריים:"]) ∧
    (mayPour true k = true) := by
  refine ⟨by decide, ?_⟩
  simp [mayPour]

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 11 = ["אף", "על", "פי", "שנתמלאו", "מים", "מערב", "שבת", "שופכין", "לתוכן", "מים", "בשבת"]) ∧
    (pourInto f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EvenAKorInTheRainySeason
