import VerifiedTalmud.Catalog
/-! 51a:3–4. Record the direction of the questions at the feast. The second exchange repeats the pattern with another word. Rabbi answers and performs what is asked. -/
namespace Talmud.BarKapparaAsksRabbi
open Catalog

def paragraph3 : List String := ["א\"ל", "בר", "קפרא", "לרבי", "מאי", "(ויקרא", "כ,", "יג)", "תועבה", "כל", "דא\"ל", "רבי", "דהכין", "הוא", "תועבה", "פרכה", "בר", "קפרא", "א\"ל", "פרשיה", "את", "א\"ל", "תיתי", "דביתכי", "תירמי", "לי", "נטלא", "אתת", "רמיא", "ליה", "א\"ל", "לר'", "קום", "רקוד", "לי", "דאימר", "לך", "הכי", "אמר", "רחמנא", "תועבה", "תועה", "אתה", "בה"]
def paragraph4 : List String := ["לכסא", "אחרינא", "א\"ל", "מאי", "(ויקרא", "יח,", "כג)", "תבל", "א\"ל", "כי", "עניינא", "קדמאה", "א\"ל", "עיביד", "לי", "דאומר", "לך", "עבד", "אמר", "ליה", "תבל", "הוא", "תבלין", "יש", "בה", "מי", "שניא", "הדא", "ביאה", "מן", "כולהון", "ביאות"]

def words : List String := paragraph3 ++ paragraph4
abbrev asked (p : Person) : Option Person := if p = «bar-kappara» then some «rabi» else none

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 1).take 2 = ["בר", "קפרא"]) else
  if p = «rabi» then decide ((words.drop 3).take 1 = ["לרבי"]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 1).take 4 = ["בר", "קפרא", "לרבי", "מאי"] ∧
     (words.drop 41).take 3 = ["תועה", "אתה", "בה"]) ∧
    (asked «bar-kappara» = some «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 64).take 5 = ["תבל", "הוא", "תבלין", "יש", "בה"]) ∧
    (asked «rabi» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarKapparaAsksRabbi
