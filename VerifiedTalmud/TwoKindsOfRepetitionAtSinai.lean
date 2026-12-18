import VerifiedTalmud.Catalog
/-! 59b:7–8. The baraita qualifies its sciatic nerve example by Rabbi Yehuda’s view. The objection treats a repetition for another purpose as insufficient. In the aligned reading circumcision and procreation recur for another purpose, while the nerve prohibition does not recur at all. -/
namespace Talmud.TwoKindsOfRepetitionAtSinai
open Catalog

def paragraph7 : List String := ["ואין", "לנו", "אלא", "גיד", "הנשה", "בלבד", "ואליבא", "דר'", "יהודה", "הני", "נמי", "לא", "איתני"]
def paragraph8 : List String := ["הני", "איתני", "לשום", "מילתא", "בעלמא", "הא", "לא", "איתני", "כלל"]

def words : List String := paragraph7 ++ paragraph8
inductive Repetition1228 where
  | absent | incidental | renewed
  deriving DecidableEq
open Repetition1228
abbrev objection1228 (r : Repetition1228) := r ≠ renewed
abbrev answer1228 (r : Repetition1228) := r = absent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase (r : Repetition1228) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 13 = ["ואין", "לנו", "אלא", "גיד", "הנשה", "בלבד", "ואליבא", "דר'", "יהודה", "הני", "נמי", "לא", "איתני"]) ∧
    ((objection1228 r ∧ ¬ answer1228 r) ↔ r = incidental) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 9 = ["הני", "איתני", "לשום", "מילתא", "בעלמא", "הא", "לא", "איתני", "כלל"]) ∧
    (answer1228 absent ∧ ¬ answer1228 incidental ∧ objection1228 incidental) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoKindsOfRepetitionAtSinai
