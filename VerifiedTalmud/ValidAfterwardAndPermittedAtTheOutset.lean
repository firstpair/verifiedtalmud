import VerifiedTalmud.Catalog
/-! 89a:13, 89a:14. Keep the distinction in number of applications separate. A pour is prescribed for the Paschal offering and a throw for the peace-offering. A doubtful designation therefore gives no common initial method here. Allow the reported substitution of pouring in place of throwing once done. The shared successful outcome now appears only on the completed-pour branch. No inference is drawn about unmentioned substitutions. -/
namespace Talmud.ValidAfterwardAndPermittedAtTheOutset
open Catalog

def paragraph13 : List String := ["אלא", "משום", "דאילו", "פסח", "בשפיכה", "ואילו", "שלמים", "בזריקה"]
def paragraph14 : List String := ["מאי", "נפקא", "מינה", "והא", "תניא", "כל", "הניתנין", "בזריקה", "שנתנן", "בשפיכה", "יצא", "אימר", "דקא", "אמרינן", "דאי", "עבד", "לכתחלה", "נמי:"]
def context89ap11 : List String := ["אלא", "משום", "מתנות", "דאילו", "פסח", "מתנה", "אחת", "ואילו", "שלמים", "שתים", "שהן", "ד'"]
def context89ap12 : List String := ["מאי", "נפקא", "מינה", "והא", "תנן", "כל", "הניתנין", "על", "מזבח", "החיצון", "שנתנן", "במתן", "אחת", "כפר"]
def words : List String := paragraph13 ++ paragraph14

def prescribed (paschal pour : Bool) := paschal == pour
def enough (paschal pour doneOnce : Bool) :=
  prescribed paschal pour || (!paschal && pour && doneOnce)

theorem twoTechniques (p : Bool) :
    ((context89ap11.drop 4).take 6 = ["פסח", "מתנה", "אחת", "ואילו", "שלמים", "שתים"] ∧
     (words.drop 3).take 5 = ["פסח", "בשפיכה", "ואילו", "שלמים", "בזריקה"]) ∧
    (prescribed true p = !prescribed false p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem afterTheFact (p d : Bool) :
    ((context89ap12.drop 10).take 4 = ["שנתנן", "במתן", "אחת", "כפר"] ∧
     (words.drop 13).take 6 = ["כל", "הניתנין", "בזריקה", "שנתנן", "בשפיכה", "יצא"] ∧
     (words.drop 22).take 4 = ["דאי", "עבד", "לכתחלה", "נמי:"]) ∧
    ((enough true p d && enough false p d) = true ↔ p = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.ValidAfterwardAndPermittedAtTheOutset
