import VerifiedTalmud.Catalog
/-! 11b:9–11. False for delegate denotes the mourner doing someone else’s work. The correction covers both kinds of engagement. In the delegated branch the location distinguishes the mourner’s house from another house. -/
namespace Talmud.WhoPerformsTheWorkDuringMourning
open Catalog

def paragraph9 : List String := ["האריסין", "והחכירין", "והקבלנין", "הרי", "אלו", "יעשו", "אחרים", "בשבילן", "החמרין", "הגמלין", "והספנין", "הרי", "אלו", "לא", "יעשו", "ואם", "היו", "מוחכרין", "או", "מושכרין", "אצל", "אחרים", "הרי", "אלו", "יעשו", "שכיר", "יום", "אפילו", "בעיר", "אחרת", "לא", "יעשה", "היתה", "מלאכת", "אחרים", "בידו", "אע\"פ", "שבקיבולת", "לא", "יעשה"]
def paragraph10 : List String := ["אף", "על", "פי", "שבקיבולת", "ולא", "מיבעיא", "שאינה", "קיבולת", "אדרבה", "קיבולת", "כדידיה", "דמי", "אלא", "אימא", "בין", "קיבולת", "בין", "שאינה", "קיבולת", "לא", "יעשה"]
def paragraph11 : List String := ["היתה", "מלאכתו", "ביד", "אחרים", "בביתו", "לא", "יעשו", "בבית", "אחר", "יעשו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev allowed61 (delegate elsewhere _contract : Bool) := delegate && elsewhere

theorem textualCase (e c : Bool) :
    ((words.drop 32).take 8 = ["היתה", "מלאכת", "אחרים", "בידו", "אע\"פ", "שבקיבולת", "לא", "יעשה"] ∧
     (words.drop 54).take 7 = ["בין", "קיבולת", "בין", "שאינה", "קיבולת", "לא", "יעשה"]) ∧
    (allowed61 false e c = false ∧ allowed61 false e (!c) = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

theorem consequence (e c : Bool) :
    ((words.drop 61).take 10 = ["היתה", "מלאכתו", "ביד", "אחרים", "בביתו", "לא", "יעשו", "בבית", "אחר", "יעשו"]) ∧
    (allowed61 true e c ≠ allowed61 false e c ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.WhoPerformsTheWorkDuringMourning
