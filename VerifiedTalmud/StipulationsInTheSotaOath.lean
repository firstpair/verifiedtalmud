import VerifiedTalmud.Catalog
/-! 18b:3–5. The first flag marks that she was bound to him at the time, the second that relations then would forbid her to him. Before betrothal and after divorce she was not bound to him, so the oath does not cover those times. The first flag marks that she was bound to him, the second that the act would make her forbidden to him; where it would not, he may not stipulate about it. -/
namespace Talmud.StipulationsInTheSotaOath
open Catalog

def paragraph3 : List String := ["הכל", "שוין", "שאין", "מתנה", "עמה", "לא", "על", "קודם", "שתתארס", "ולא", "על", "אחר", "שתתגרש"]
def paragraph4 : List String := ["נסתרה", "לאחד", "ונטמאת", "ואח\"כ", "החזירה", "לא", "היה", "מתנה", "עמה"]
def paragraph5 : List String := ["זה", "הכלל", "כל", "שתבעל", "ולא", "היתה", "אסורה", "לו", "לא", "היה", "מתנה", "עמה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayStipulate (married wouldForbid : Bool) := married && wouldForbid

theorem textualCase (w : Bool) :
    ((words.drop 0).take 13 = ["הכל", "שוין", "שאין", "מתנה", "עמה", "לא", "על", "קודם", "שתתארס", "ולא", "על", "אחר", "שתתגרש"]) ∧
    (mayStipulate false w = false ∧ mayStipulate true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    ((words.drop 22).take 12 = ["זה", "הכלל", "כל", "שתבעל", "ולא", "היתה", "אסורה", "לו", "לא", "היה", "מתנה", "עמה"]) ∧
    (mayStipulate m false = false ∧ mayStipulate true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.StipulationsInTheSotaOath
