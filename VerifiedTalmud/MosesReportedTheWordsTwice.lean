import VerifiedTalmud.Catalog
/-! 87a:7. One verse says “Moses returned the words of the people,” another “Moses told the words of the people”; the baraita reads them as two reports, made on different days. The first flag marks a report of the same words of the people, the second a different verb; the repetition with a new verb shows a second report. -/
namespace Talmud.MosesReportedTheWordsTwice
open Catalog

def words : List String := ["שלישי", "למאי", "לכדתניא", "(שמות", "יט,", "ח)", "וישב", "משה", "את", "דברי", "העם", "אל", "ה'", "וכתיב", "ויגד", "משה", "את", "דברי", "העם", "אל", "ה'"]

abbrev reports (returned told : Nat) : Nat := returned + told
abbrev repeatedReport (sameWords differentVerb : Bool) := sameWords && differentVerb

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 6).take 2 = ["וישב", "משה"]) else
  false

theorem textualCase (r t : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 6).take 5 = ["וישב", "משה", "את", "דברי", "העם"]) ∧
    (r = 1 → t = 1 → reports r t = 2) := by
  refine ⟨by decide, ?_⟩
  unfold reports
  omega

theorem consequence (s : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 14).take 5 = ["ויגד", "משה", "את", "דברי", "העם"]) ∧
    (repeatedReport true true = true ∧ repeatedReport s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MosesReportedTheWordsTwice
