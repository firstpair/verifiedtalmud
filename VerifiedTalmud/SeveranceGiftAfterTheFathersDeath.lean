import VerifiedTalmud.Catalog
/-! 16b:11–14. Fix release by signs of maturity. Record entitlement of the father, the maidservant and her brothers in that order. The father’s right does not pass to his sons. His death need not itself be the cause of release. -/
namespace Talmud.SeveranceGiftAfterTheFathersDeath
open Catalog

def paragraph11 : List String := ["תני", "חדא", "ענק", "עבד", "עברי", "לעצמו", "וענק", "אמה", "העבריה", "לעצמה", "ותניא", "אידך", "ענק", "אמה", "העבריה", "ומציאתה", "לאביה", "ואין", "לרבה", "אלא", "שכר", "בטלה", "בלבד"]
def paragraph12 : List String := ["מאי", "לאו", "הא", "דנפקא", "בסימנים", "והא", "דנפקא", "לה", "במיתת", "אב"]
def paragraph13 : List String := ["לא", "אידי", "ואידי", "דנפקא", "לה", "בסימנין", "ולא", "קשיא", "הא", "דאיתיה", "לאב", "הא", "דליתיה", "לאב"]
def paragraph14 : List String := ["בשלמא", "ענק", "אמה", "העבריה", "לעצמה", "למעוטי", "אחין", "דתניא", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם", "אותם", "לבניכם", "ולא", "בנותיכם", "לבניכם", "מכאן", "שאין", "אדם", "מוריש", "זכות", "בתו", "לבנו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev recipients (fatherAlive : Bool) := (fatherAlive, !fatherAlive, false)

theorem textualCase (f : Bool) :
    ((words.drop 6).take 4 = ["וענק", "אמה", "העבריה", "לעצמה"] ∧
     (words.drop 12).take 5 = ["ענק", "אמה", "העבריה", "ומציאתה", "לאביה"] ∧
     (words.drop 33).take 6 = ["לא", "אידי", "ואידי", "דנפקא", "לה", "בסימנין"]) ∧
    (recipients f ≠ recipients (!f)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 41).take 6 = ["הא", "דאיתיה", "לאב", "הא", "דליתיה", "לאב"] ∧
     (words.drop 67).take 7 = ["מכאן", "שאין", "אדם", "מוריש", "זכות", "בתו", "לבנו"]) ∧
    (recipients false = (false,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeveranceGiftAfterTheFathersDeath
