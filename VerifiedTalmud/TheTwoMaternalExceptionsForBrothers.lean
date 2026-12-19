import VerifiedTalmud.Catalog
/-! 22b:5. In this Mishnah’s brotherhood classification the preceding case of a mamzer is included. The two maternal exceptions therefore cannot be replaced by a general demand for unblemished lineage. The quoted wording from Exodus speaks of the maidservant and her children. Mark only its direct subject, without treating that citation as the separate source for the second exception. -/
namespace Talmud.TheTwoMaternalExceptionsForBrothers
open Catalog

def words : List String := ["חוץ", "ממי", "שיש", "לו", "אח", "מן", "השפחה", "ומן", "העובדת", "כוכבים:", "מ\"ט", "אמר", "קרא", "(שמות", "כא,", "ד)", "האשה", "וילדיה", "תהיה", "לאדוניה:"]

def context22bp4 : List String := ["ה\"נ", "מטמא", "הוא", "לאח", "כשר", "ואין", "מטמא", "לאח", "פסול", "קמ\"ל", "ואימא", "ה\"נ", "התם", "לאפוקי", "קיימא", "הכא", "אחיו", "הוא:"]
inductive Case where
  | ordinary | impairedLineage | maidservant | gentile
  deriving DecidableEq
def included (x : Case) := x != .maidservant && x != .gentile
def cited (x : Case) := x == .maidservant

theorem textualCase (x : Case) :
    ((words.drop 0).take 10 = ["חוץ", "ממי", "שיש", "לו", "אח", "מן", "השפחה", "ומן", "העובדת", "כוכבים:"]) ∧
    (((context22bp4.drop 15).take 3 = ["הכא", "אחיו", "הוא:"]) ∧ (included x = true ↔ x = .ordinary ∨ x = .impairedLineage)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Case) :
    ((words.drop 16).take 4 = ["האשה", "וילדיה", "תהיה", "לאדוניה:"]) ∧
    ((included x = false ∧ cited x = false) ↔ x = .gentile) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TheTwoMaternalExceptionsForBrothers
