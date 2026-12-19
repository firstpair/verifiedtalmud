import VerifiedTalmud.Catalog
/-! 112a:9–13. Record the former rule of departure with payment. The revision separates an evidentiary requirement, an appeal to the couple and a limited annulment. It does not determine the truth of an allegation. The release concerns only the husband. Whether the vow covered a prospective yavam still turns on inclusion of the future event in the woman’s intention. -/
namespace Talmud.ThreeDeclarationsAndTheYavam
open Catalog

def paragraph9 : List String := ["הנודרת", "הנאה", "וכו':", "תנן", "התם", "בראשונה", "היו", "אומרים", "שלש", "נשים", "יוצאות", "ונוטלות", "כתובה"]
def paragraph10 : List String := ["האומרת", "טמאה", "אני", "לך", "השמים", "ביני", "לבינך", "נטולה", "אני", "מן", "היהודים"]
def paragraph11 : List String := ["חזרו", "לומר", "שלא", "תהא", "אשה", "נותנת", "עיניה", "באחר", "ומקלקלת", "על", "בעלה", "אלא", "האומרת", "טמאה", "אני", "לך", "תביא", "ראיה", "לדבריה", "השמים", "ביני", "לבינך", "יעשו", "דרך", "בקשה"]
def paragraph12 : List String := ["נטולה", "אני", "מן", "היהודים", "יפר", "חלקו", "ומשמשתו", "ותהא", "נטולה", "מן", "היהודים"]
def paragraph13 : List String := ["איבעיא", "להו", "נטולה", "אני", "מן", "היהודים", "ליבם", "מהו", "מי", "מסקה", "אדעתה", "דמיית", "בעלה", "ונפלה", "קמי", "יבם", "או", "לא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
inductive Claim where
  | defiled | privateClaim | withdrawn
  deriving DecidableEq
inductive Response where
  | leave | evidence | request | partialRelease
  deriving DecidableEq
def answer (old : Bool) (x : Claim) :=
  if old then Response.leave else match x with
    | .defiled => .evidence
    | .privateClaim => .request
    | .withdrawn => .partialRelease
def remaining (included husband : Bool) := included && !husband

theorem textualCase (x y : Claim) :
    ((words.drop 5).take 8 = ["בראשונה", "היו", "אומרים", "שלש", "נשים", "יוצאות", "ונוטלות", "כתובה"] ∧
     (words.drop 14).take 10 = ["טמאה", "אני", "לך", "השמים", "ביני", "לבינך", "נטולה", "אני", "מן", "היהודים"] ∧
     (words.drop 24).take 2 = ["חזרו", "לומר"] ∧
     (words.drop 40).take 3 = ["תביא", "ראיה", "לדבריה"] ∧
     (words.drop 46).take 3 = ["יעשו", "דרך", "בקשה"] ∧
     (words.drop 53).take 2 = ["יפר", "חלקו"]) ∧
    (answer true x = answer true y ∧ (answer false x = answer false y ↔ x = y) ∧ answer false x ≠ answer true x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (intended : Bool) :
    ((words.drop 56).take 4 = ["ותהא", "נטולה", "מן", "היהודים"] ∧
     (words.drop 62).take 6 = ["נטולה", "אני", "מן", "היהודים", "ליבם", "מהו"] ∧
     (words.drop 68).take 10 = ["מי", "מסקה", "אדעתה", "דמיית", "בעלה", "ונפלה", "קמי", "יבם", "או", "לא"]) ∧
    (remaining intended true = false ∧ (remaining intended false = true ↔ intended = true)) := by
  refine ⟨by decide, ?_⟩
  cases intended <;> decide

end Talmud.ThreeDeclarationsAndTheYavam
