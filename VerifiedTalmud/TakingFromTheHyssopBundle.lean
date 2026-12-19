import VerifiedTalmud.Catalog
/-! 27a:25–26. Given the binding requirement for hyssop, Rabbi Yehuda uses the shared verb for taking to impose it on the lulav group as well. Hold other conditions fixed. The Rabbis decline this analogy. The baraita on 27a:24 supplies the validity of either arrangement on their view. -/
namespace Talmud.TakingFromTheHyssopBundle
open Catalog

def paragraph25 : List String := ["מאי", "טעמא", "דר'", "יהודה", "גמר", "קיחה", "קיחה", "מאגודת", "אזוב"]
def paragraph26 : List String := ["מה", "להלן", "באגודה", "אף", "כאן", "באגודה", "ורבנן", "לא", "גמרי", "קיחה", "קיחה"]

def words : List String := paragraph25 ++ paragraph26
def context27ap24 : List String := ["תנאי", "היא", "דתניא", "לולב", "בין", "אגוד", "בין", "שאינו", "אגוד", "כשר", "ר'", "יהודה", "אומר", "אגוד", "כשר", "שאינו", "אגוד", "פסול"]
def fit (transfer bound : Bool) := !transfer || bound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase (bound : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["מאי", "טעמא", "דר'", "יהודה", "גמר", "קיחה", "קיחה", "מאגודת", "אזוב"] ∧
     (words.drop 9).take 6 = ["מה", "להלן", "באגודה", "אף", "כאן", "באגודה"]) ∧
    ((context27ap24.drop 3).take 7 = ["לולב", "בין", "אגוד", "בין", "שאינו", "אגוד", "כשר"] ∧ (fit true bound = true ↔ bound = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases bound <;> decide

theorem consequence (bound : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 5 = ["ורבנן", "לא", "גמרי", "קיחה", "קיחה"]) ∧
    ((context27ap24.drop 3).take 7 = ["לולב", "בין", "אגוד", "בין", "שאינו", "אגוד", "כשר"] ∧ (fit true bound ≠ fit false bound ↔ bound = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases bound <;> decide

end Talmud.TakingFromTheHyssopBundle
