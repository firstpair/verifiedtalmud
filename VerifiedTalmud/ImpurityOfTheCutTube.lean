import VerifiedTalmud.Catalog
/-! 23b:3–4. Contact with a creeping animal fails the test of transmitting impurity to a person. Ordinary corpse impurity would demand sprinkling. Model the seventh day after that step. Abaye’s reply distinguishes adopting an existing degree of impurity from inventing susceptibility, as in treating an ax as a seat. The broad and narrow tests differ for precisely the first case. -/
namespace Talmud.ImpurityOfTheCutTube
open Catalog

def paragraph3 : List String := ["אלמה", "תניא", "חותכה", "ומטבילה", "טעון", "טבילה", "טבילה", "אין", "הזאת", "שלישי", "ושביעי", "לא", "אלא", "עשאוה", "כטמא", "מת", "בשביעי", "שלו"]
def paragraph4 : List String := ["והתניא", "מעולם", "לא", "חידשו", "דבר", "בפרה"]

def words : List String := paragraph3 ++ paragraph4
def context23bp5 : List String := ["אמר", "אביי", "שלא", "אמרו", "קורדום", "מטמא", "מושב", "כדתניא", "(ויקרא", "טו,", "ו)", "והיושב", "על", "הכלי", "יכול", "כפה", "סאה", "וישב", "עליה", "תרקב", "וישב", "עליה", "יהא", "טמא"]
def context23bp2 : List String := ["אלא", "מעתה", "לא", "תטמא", "אדם", "אלמה", "תניא", "חותכה", "ומטבילה", "טעון", "טבילה", "ואלא", "עשאוה", "כטמא", "מת", "אי", "הכי", "תיבעי", "הזאת", "שלישי", "ושביעי"]
inductive Analogy where
  | creeping | corpse | seventh
  deriving DecidableEq
def fits (a : Analogy) := a != .creeping && !(a == .corpse)
def novel (stricter newKind : Bool) (broad : Bool) := newKind || (stricter && broad)
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context23bp5.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (a : Analogy) :
    ((words.drop 2).take 4 = ["חותכה", "ומטבילה", "טעון", "טבילה"] ∧
     (words.drop 8).take 4 = ["הזאת", "שלישי", "ושביעי", "לא"] ∧
     (words.drop 13).take 5 = ["עשאוה", "כטמא", "מת", "בשביעי", "שלו"]) ∧
    (((context23bp2.drop 2).take 3 = ["לא", "תטמא", "אדם"]) ∧ (fits a = true ↔ a = .seventh)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (stricter kind : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 5 = ["מעולם", "לא", "חידשו", "דבר", "בפרה"]) ∧
    (((context23bp5.drop 2).take 5 = ["שלא", "אמרו", "קורדום", "מטמא", "מושב"]) ∧ (novel stricter kind true ≠ novel stricter kind false ↔ stricter = true ∧ kind = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases stricter <;> cases kind <;> decide

end Talmud.ImpurityOfTheCutTube
