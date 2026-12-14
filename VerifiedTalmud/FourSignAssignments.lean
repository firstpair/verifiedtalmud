import VerifiedTalmud.Catalog
/-! 33a:13. Number the four moral categories and their four signs separately in textual order. This concerns a literary list, not a medical diagnosis. Use zero-based indices, retaining the order of the original list. -/
namespace Talmud.FourSignAssignments
open Catalog

def words : List String := ["ת\"ר", "ד'", "סימנין", "הן", "סימן", "לעבירה", "הדרוקן", "סימן", "לשנאת", "חנם", "ירקון", "סימן", "לגסות", "הרוח", "עניות", "סימן", "ללה\"ר", "אסכרה"]

abbrev signs := [(0,0),(1,1),(2,2),(3,3)]

theorem textualCase  :
    ((words.drop 1).take 3 = ["ד'", "סימנין", "הן"]) ∧
    ((signs.map Prod.fst).Nodup ∧ (signs.map Prod.snd).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["סימן", "לשנאת", "חנם", "ירקון"] ∧
     (words.drop 11).take 4 = ["סימן", "לגסות", "הרוח", "עניות"]) ∧
    (signs.filter (fun p => p.1 != 1 && p.1 != 2) = [(0,0),(3,3)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourSignAssignments
