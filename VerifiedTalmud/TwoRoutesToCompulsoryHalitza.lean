import VerifiedTalmud.Catalog
/-! 111b:11–12. Number days from one. The first thirty days include day thirty. Hold the claim of nonconsummation fixed. Before means during the husband’s lifetime. Strategic denotes a vow intended to elicit this outcome. False here leaves a request. -/
namespace Talmud.TwoRoutesToCompulsoryHalitza
open Catalog

def paragraph11 : List String := ["היבמה", "שאמרה", "בתוך", "שלשים", "יום", "לא", "נבעלתי", "כופין", "אותו", "שיחלוץ", "לה", "לאחר", "שלשים", "יום", "מבקשין", "הימנו", "שיחלוץ", "לה", "ובזמן", "שהוא", "מודה", "אפילו", "לאחר", "שנים", "עשר", "חדש", "כופין", "אותו", "שיחלוץ", "לה"]
def paragraph12 : List String := ["הנודרת", "הנאה", "מיבמה", "בחיי", "בעלה", "כופין", "אותו", "שיחלוץ", "לה", "לאחר", "מיתת", "בעלה", "מבקשין", "הימנו", "שיחלוץ", "לה", "ואם", "נתכוונה", "לכך", "אפי'", "בחיי", "בעלה", "מבקשין", "הימנו", "שיחלוץ", "לה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev compelClaim (days : Nat) (admits : Bool) := days ≤ 30 ∨ admits = true
abbrev compelVow (before strategic : Bool) := before && !strategic

theorem textualCase (d : Nat) :
    ((words.drop 2).take 5 = ["בתוך", "שלשים", "יום", "לא", "נבעלתי"] ∧
     (words.drop 11).take 7 = ["לאחר", "שלשים", "יום", "מבקשין", "הימנו", "שיחלוץ", "לה"] ∧
     (words.drop 18).take 12 = ["ובזמן", "שהוא", "מודה", "אפילו", "לאחר", "שנים", "עשר", "חדש", "כופין", "אותו", "שיחלוץ", "לה"]) ∧
    ((compelClaim d true ∧ ¬ compelClaim d false) ↔ 30 < d) := by
  refine ⟨by decide, ?_⟩
  simp [compelClaim]

theorem consequence (b s : Bool) :
    ((words.drop 30).take 5 = ["הנודרת", "הנאה", "מיבמה", "בחיי", "בעלה"] ∧
     (words.drop 46).take 10 = ["ואם", "נתכוונה", "לכך", "אפי'", "בחיי", "בעלה", "מבקשין", "הימנו", "שיחלוץ", "לה:"]) ∧
    (compelVow b s = true ↔ b = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.TwoRoutesToCompulsoryHalitza
