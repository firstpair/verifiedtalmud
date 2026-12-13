import VerifiedTalmud.Catalog
/-! 52a:26. Group order in the procession. Distinguish order of mention and observed positions from hoped-for leadership. -/
namespace Talmud.ProcessionGroups
open Catalog

def words : List String := ["משה", "ואהרן", "מהלכין", "בדרך", "ונדב", "ואביהוא", "מהלכין", "אחריהן", "וכל", "ישראל", "אחריהן", "אמר", "לו", "נדב", "לאביהוא"]

def front := [«moses»,«aaron»]
def following := [«nadav»,«abihu»]
def wish (speaker listener : Person) := if speaker = «nadav» ∧ listener = «abihu» then [speaker,listener] else []
theorem pairing : front = [«moses»,«aaron»] ∧ following = wish «nadav» «abihu» ∧
    (front ++ following).Nodup ∧ words.take 2 = ["משה","ואהרן"] ∧
    (words.drop 4).take 2 = ["ונדב","ואביהוא"] := by decide
theorem disjoint (p : Person) (h : p ∈ wish «nadav» «abihu») : p ∉ [«moses»,«aaron»] := by
  have base : ∀ q ∈ wish «nadav» «abihu», q ∉ [«moses»,«aaron»] := by decide
  exact base p h
theorem roles (p q : Person) : wish p q ≠ [] ↔ p = «nadav» ∧ q = «abihu» := by
  unfold wish; split <;> simp_all

end Talmud.ProcessionGroups
