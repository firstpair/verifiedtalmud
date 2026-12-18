import VerifiedTalmud.Catalog
/-! 74a:4–9. The flag says whether the offering comes for a sin. The flag says whether the sin was intentional, as with a false oath. -/
namespace Talmud.ThreeVersesForThePriest
open Catalog

def paragraph4 : List String := ["הא", "שתהא", "עבודתה", "כשרה", "בו", "מהכא", "נפקא"]
def paragraph5 : List String := ["מהתם", "נפקא", "מנין", "לכהן", "שבא", "ומקריב", "קרבנותיו", "בכל", "עת", "ובכל", "שעה", "שירצה", "תלמוד", "לאמר", "(דברים", "יח,", "ו)", "ובא", "בכל", "אות", "נפשו", "ושרת"]
def paragraph6 : List String := ["אי", "מהתם", "הוה", "אמינא", "הני", "מילי", "דבר", "שאין", "בא", "על", "חטא", "אבל", "דבר", "שבא", "על", "חטא", "אימא", "לא"]
def paragraph7 : List String := ["והא", "נמי", "מהכא", "נפקא", "מהתם", "נפקא", "(במדבר", "טו,", "כח)", "וכפר", "הכהן", "על", "הנפש", "השוגגת", "בחטאה", "בשגגה", "מלמד", "שהכהן", "מתכפר", "על", "ידי", "עצמו"]
def paragraph8 : List String := ["אי", "מההוא", "הוה", "אמינא", "הני", "מילי", "בשוגג", "אבל", "במזיד", "לא", "קמ\"ל"]
def paragraph9 : List String := ["במזיד", "היכי", "משכחת", "לה", "בזדון", "שבועה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev byDeut2242 (sin : Bool) := !sin
abbrev byNumbers2242 (intentional : Bool) := !intentional

theorem textualCase  :
    ((words.drop 33).take 14 = ["הני", "מילי", "דבר", "שאין", "בא", "על", "חטא", "אבל", "דבר", "שבא", "על", "חטא", "אימא", "לא"]) ∧
    (byDeut2242 true = false ∧ byDeut2242 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 73).take 6 = ["הני", "מילי", "בשוגג", "אבל", "במזיד", "לא"]) ∧
    (byNumbers2242 true = false ∧ byNumbers2242 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeVersesForThePriest
