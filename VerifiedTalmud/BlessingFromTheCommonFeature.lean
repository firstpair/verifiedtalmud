import VerifiedTalmud.Catalog
/-! 35a:9–12. The flag says whether the source is the vineyard rather than standing grain. Benefit that requires a blessing. -/
namespace Talmud.BlessingFromTheCommonFeature
open Catalog

def paragraph9 : List String := ["דיליף", "מכרם", "מה", "כרם", "דבר", "שנהנה", "וטעון", "ברכה", "אף", "כל", "דבר", "שנהנה", "טעון", "ברכה"]
def paragraph10 : List String := ["איכא", "למפרך", "מה", "לכרם", "שכן", "חייב", "בעוללות"]
def paragraph11 : List String := ["קמה", "תוכיח", "מה", "לקמה", "שכן", "חייבת", "בחלה"]
def paragraph12 : List String := ["כרם", "יוכיח", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "דבר", "שנהנה", "וטעון", "ברכה", "אף", "כל", "דבר", "שנהנה", "טעון", "ברכה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev olelot2246 (vine : Bool) := vine
abbrev challa2246 (vine : Bool) := !vine
abbrev blessing2246 (benefit : Bool) := benefit

theorem textualCase  :
    ((words.drop 16).take 5 = ["מה", "לכרם", "שכן", "חייב", "בעוללות"] ∧
     (words.drop 23).take 5 = ["מה", "לקמה", "שכן", "חייבת", "בחלה"]) ∧
    ((olelot2246 true && olelot2246 false) = false ∧ (challa2246 true && challa2246 false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 7 = ["הצד", "השוה", "שבהן", "דבר", "שנהנה", "וטעון", "ברכה"]) ∧
    (blessing2246 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingFromTheCommonFeature
