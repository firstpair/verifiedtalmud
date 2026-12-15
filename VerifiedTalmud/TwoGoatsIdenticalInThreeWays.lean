import VerifiedTalmud.Catalog
/-! 62b:1–4. The first flag says the goats are identical, the second that the Torah amplified by repeating “goat”. Because the repetition amplifies, the pair is valid even when not identical. They require, ab initio, that the goats match in appearance, in height and in value: the ideal pair needs all three. -/
namespace Talmud.TwoGoatsIdenticalInThreeWays
open Catalog

def paragraph1 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "טז,", "ה)", "יקח", "שני", "שעירי", "עזים", "מיעוט", "שעירי", "שנים", "מה", "תלמוד", "לומר", "שני", "שיהיו", "שניהן", "שוים", "מניין", "אע\"פ", "שאין", "שניהן", "שוין", "כשירין", "תלמוד", "לומר", "שעיר", "שעיר", "ריבה"]
def paragraph2 : List String := ["טעמא", "דרבי", "רחמנא", "הא", "לא", "רבי", "רחמנא", "הוה", "אמינא", "פסולין", "עיכובא", "מנא", "לן"]
def paragraph3 : List String := ["סלקא", "דעתך", "אמינא", "שני", "שני", "שני", "כתיב"]
def paragraph4 : List String := ["והשתא", "דרבי", "רחמנא", "שעיר", "שעיר", "שני", "שני", "שני", "למה", "לי", "חד", "למראה", "וחד", "לקומה", "וחד", "לדמים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev goatsValid (identical amplified : Bool) : Bool := identical || amplified
abbrev idealPair (look height price : Bool) : Bool := look && height && price

theorem textualCase (i : Bool) :
    ((words.drop 25).take 5 = ["תלמוד", "לומר", "שעיר", "שעיר", "ריבה"]) ∧
    (goatsValid i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l h p : Bool) :
    ((words.drop 60).take 6 = ["חד", "למראה", "וחד", "לקומה", "וחד", "לדמים"]) ∧
    (idealPair l h p = true ↔ (l = true ∧ h = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> cases p <;> decide

end Talmud.TwoGoatsIdenticalInThreeWays
