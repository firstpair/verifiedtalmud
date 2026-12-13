import VerifiedTalmud.Catalog
/-! 36a:16. For disjoint pairs and other voters, the difference between the two schedules in the objection to Rav equals the number of pairs. The distinction concerns the count of votes, separate from permission to take part. With a single teacher-student pair, counting both separately would turn a shortfall into a sufficient count for exactly one threshold. This states the numerical issue raised against Rav. -/
namespace Talmud.RavOnTeacherAndStudentAsVotes
open Catalog

def words : List String := ["אמר", "רב", "שונה", "אדם", "לתלמידו", "ודן", "עמו", "בדיני", "נפשות", "מיתיבי", "הטהרות", "והטמאות", "האב", "ובנו", "הרב", "ותלמידו", "מונין", "להם", "שנים", "דיני", "ממונות", "ודיני", "נפשות", "ודיני", "מכות", "קידוש", "החדש", "ועיבור", "שנה", "אב", "ובנו", "הרב", "ותלמידו", "אין", "מונין", "להן", "אלא", "אחד"]

def voices (pairs others : Nat) (independent : Bool) := (if independent then 2 else 1)*pairs + others

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (p n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 9 = ["הטהרות", "והטמאות", "האב", "ובנו", "הרב", "ותלמידו", "מונין", "להם", "שנים"] ∧
     (words.drop 33).take 5 = ["אין", "מונין", "להן", "אלא", "אחד"]) ∧
    (voices p n true = voices p n false + p) := by
  refine ⟨by decide, ?_⟩
  simp [voices] <;> omega

theorem consequence (k n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 7 = ["שונה", "אדם", "לתלמידו", "ודן", "עמו", "בדיני", "נפשות"] ∧
     (words.drop 31).take 7 = ["הרב", "ותלמידו", "אין", "מונין", "להן", "אלא", "אחד"]) ∧
    ((voices 1 n false < k ∧ k ≤ voices 1 n true) ↔ k = n + 2) := by
  refine ⟨by decide, ?_⟩
  simp [voices] <;> omega

end Talmud.RavOnTeacherAndStudentAsVotes
