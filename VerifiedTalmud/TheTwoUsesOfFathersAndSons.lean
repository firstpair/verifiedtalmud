import VerifiedTalmud.Catalog
/-! 27b:14–17. The baraita assigns personal responsibility to the final clause, leaving the earlier wording for testimony. Test only the two reciprocal parent-child exclusions. The reconciliation requires the descendants to continue the conduct. An ancestral act alone never satisfies the qualified reading. This addresses attribution of wrongdoing, separate from the admissibility of testimony. -/
namespace Talmud.TheTwoUsesOfFathersAndSons
open Catalog

def paragraph14 : List String := ["גמ׳", "מנהני", "מילי", "דת\"ר", "(דברים", "כד,", "טז)", "לא", "יומתו", "אבות", "על", "בנים", "מה", "ת\"ל", "אם", "ללמד", "שלא", "יומתו", "אבות", "בעון", "בנים", "ובנים", "בעון", "אבות", "הרי", "כבר", "נאמר", "(דברים", "כד,", "טז)", "איש", "בחטאו", "יומתו"]
def paragraph15 : List String := ["אלא", "לא", "יומתו", "אבות", "על", "בנים", "בעדות", "בנים", "ובנים", "לא", "יומתו", "על", "אבות", "בעדות", "אבות"]
def paragraph16 : List String := ["ובנים", "בעון", "אבות", "לא", "והכתיב", "(שמות", "לד,", "ז)", "פוקד", "עון", "אבות", "על", "בנים"]
def paragraph17 : List String := ["התם", "כשאוחזין", "מעשה", "אבותיהן", "בידיהן"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def testimony (fatherForChild childForFather : Bool) := !fatherForChild && !childForFather
def attributed (parent repeatsAct : Bool) := parent && repeatsAct

theorem textualCase (a b : Bool) :
    ((words.drop 14).take 10 = ["אם", "ללמד", "שלא", "יומתו", "אבות", "בעון", "בנים", "ובנים", "בעון", "אבות"] ∧
     (words.drop 30).take 3 = ["איש", "בחטאו", "יומתו"] ∧
     (words.drop 39).take 9 = ["בעדות", "בנים", "ובנים", "לא", "יומתו", "על", "אבות", "בעדות", "אבות"]) ∧
    (testimony a b = testimony b a ∧ (testimony a b = false ↔ a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (parent : Bool) :
    ((words.drop 48).take 4 = ["ובנים", "בעון", "אבות", "לא"] ∧
     (words.drop 56).take 5 = ["פוקד", "עון", "אבות", "על", "בנים"] ∧
     (words.drop 61).take 5 = ["התם", "כשאוחזין", "מעשה", "אבותיהן", "בידיהן"]) ∧
    (attributed parent false = false ∧ (attributed parent true ≠ attributed parent false ↔ parent = true)) := by
  refine ⟨by decide, ?_⟩
  cases parent <;> decide

end Talmud.TheTwoUsesOfFathersAndSons
