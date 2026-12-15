import VerifiedTalmud.Catalog
/-! 2a:1–2. Restrict the model to the two profiles described in the mishna. Lack of awareness here goes with reliance on the court. In the second profile the qualified judge or student acts despite knowing the ruling is mistaken. Compare arbitrary timings. -/
namespace Talmud.RelianceDespiteTheJudgesOwnConduct
open Catalog

def paragraph1 : List String := ["מתני׳", "הורו", "בית", "דין", "לעבור", "על", "אחת", "מכל", "מצות", "האמורות", "בתורה", "והלך", "היחיד", "ועשה", "שוגג", "על", "פיהם", "בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "פטור", "מפני", "שתלה", "בב\"ד"]
def paragraph2 : List String := ["הורו", "ב\"ד", "וידע", "אחד", "מהן", "שטעו", "או", "תלמיד", "והוא", "ראוי", "להוראה", "והלך", "ועשה", "על", "פיהן", "בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "הרי", "זה", "חייב", "מפני", "שלא", "תלה", "בב\"ד", "זה", "הכלל", "התולה", "בעצמו", "חייב", "והתולה", "בב\"ד", "פטור:"]

def words : List String := paragraph1 ++ paragraph2
inductive Conduct58 where | together | later | alone deriving DecidableEq
abbrev liable58 (qualified aware : Bool) (_conduct : Conduct58) := qualified && aware

theorem textualCase (q : Bool) (t : Conduct58) :
    ((words.drop 17).take 16 = ["בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "פטור", "מפני", "שתלה", "בב\"ד"]) ∧
    (liable58 q false t = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> rfl

theorem consequence (a b : Conduct58) :
    ((words.drop 35).take 9 = ["וידע", "אחד", "מהן", "שטעו", "או", "תלמיד", "והוא", "ראוי", "להוראה"] ∧
     (words.drop 67).take 8 = ["זה", "הכלל", "התולה", "בעצמו", "חייב", "והתולה", "בב\"ד", "פטור:"]) ∧
    (liable58 true true a = true ∧ liable58 true true a ≠ liable58 true false b) := by
  refine ⟨by decide, ?_⟩
  simp [liable58]

end Talmud.RelianceDespiteTheJudgesOwnConduct
