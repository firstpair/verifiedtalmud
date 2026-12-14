import VerifiedTalmud.Catalog
/-! 74b:6–7. Code 1 is second tithe, 2 teruma and 3 sacrificial food. The steps are taken in order. One verse for each of washing, sunset and atonement. -/
namespace Talmud.ThreeStagesOfPurity
open Catalog

def paragraph6 : List String := ["ותו", "הא", "דתנן", "טבל", "ועלה", "אוכל", "במעשר", "העריב", "שמשו", "אוכל", "בתרומה", "הביא", "כפרה", "אוכל", "בקדשים", "מנא", "לן"]
def paragraph7 : List String := ["אמר", "רבא", "אמר", "רב", "חסדא", "תלתא", "קראי", "כתיבי", "כתיב", "(ויקרא", "כב,", "ו)", "ולא", "יאכל", "מן", "הקדשים", "כי", "אם", "רחץ", "בשרו", "במים", "הא", "רחץ", "טהור", "וכתיב", "(ויקרא", "כב,", "ז)", "ובא", "השמש", "וטהר", "ואחר", "יאכל", "מן", "הקדשים", "וכתיב", "(ויקרא", "יב,", "ח)", "וכפר", "עליה", "הכהן", "וטהרה", "הא", "כיצד", "כאן", "למעשר", "כאן", "לתרומה", "כאן", "לקדשים"]

def words : List String := paragraph6 ++ paragraph7
abbrev stage (immersed sunset atoned : Bool) : Nat := if atoned then 3 else if sunset then 2 else if immersed then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 5 = ["אמר", "רבא", "אמר", "רב", "חסדא"]) else
  if p = «rav-chisda» then decide ((words.drop 19).take 4 = ["אמר", "רב", "חסדא", "תלתא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 4 = ["טבל", "ועלה", "אוכל", "במעשר"]) ∧
    (stage true false false = 1 ∧ stage true true false = 2 ∧ stage true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 22).take 3 = ["תלתא", "קראי", "כתיבי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeStagesOfPurity
