import VerifiedTalmud.Catalog
/-! 30b:12–14. Compare the judge with a witness only within these listed cautions. Advocacy means defending an erroneous ruling and the student participates in deliberation. For either role test joining a known robber while holding the other two concerns fixed. -/
namespace Talmud.DistanceFromFalsehoodInCourt
open Catalog

def paragraph12 : List String := ["(סימן", "סניגרון", "בור", "גזלת", "מרמה)"]
def paragraph13 : List String := ["ת\"ר", "מנין", "לדיין", "שלא", "יעשה", "סניגרון", "לדבריו", "תלמוד", "לומר", "(שמות", "כג,", "ז)", "מדבר", "שקר", "תרחק", "ומנין", "לדיין", "שלא", "ישב", "תלמיד", "בור", "לפניו", "ת\"ל", "מדבר", "שקר", "תרחק"]
def paragraph14 : List String := ["מנין", "לדיין", "שיודע", "לחבירו", "שהוא", "גזלן", "וכן", "עד", "שיודע", "בחבירו", "שהוא", "גזלן", "מנין", "שלא", "יצטרף", "עמו", "תלמוד", "לומר", "מדבר", "שקר", "תרחק"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev barred1974 (judge advocacy ignorant knownRobber : Bool) := (judge && (advocacy || ignorant)) || knownRobber

theorem textualCase (a i k : Bool) :
    ((words.drop 6).take 6 = ["מנין", "לדיין", "שלא", "יעשה", "סניגרון", "לדבריו"] ∧
     (words.drop 20).take 7 = ["ומנין", "לדיין", "שלא", "ישב", "תלמיד", "בור", "לפניו"]) ∧
    (barred1974 true a i k ≠ barred1974 false a i k ↔ k = false ∧ (a = true ∨ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> cases k <;> decide

theorem consequence (j a i : Bool) :
    ((words.drop 37).take 10 = ["וכן", "עד", "שיודע", "בחבירו", "שהוא", "גזלן", "מנין", "שלא", "יצטרף", "עמו"]) ∧
    (barred1974 j a i true ≠ barred1974 j a i false ↔ j = false ∨ (a = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases a <;> cases i <;> decide

end Talmud.DistanceFromFalsehoodInCourt
