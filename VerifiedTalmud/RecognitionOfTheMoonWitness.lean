import VerifiedTalmud.Catalog
/-! 22a:13–14. Hold other witness requirements fixed. Vouched means identity is established by sufficient accompanying testimony. Leave open how many people are required to establish identity. -/
namespace Talmud.RecognitionOfTheMoonWitness
open Catalog

def paragraph13 : List String := ["מתני׳", "אם", "אינן", "מכירין", "אותו", "משלחין", "עמו", "אחר", "להעידו", "בראשונה", "היו", "מקבלין", "עדות", "החדש", "מכל", "אדם", "משקלקלו", "הבייתוסים", "התקינו", "שלא", "יהו", "מקבלין", "אלא", "מן", "המכירין:"]
def paragraph14 : List String := ["גמ׳", "מאי", "אחר", "חד"]

def words : List String := paragraph13 ++ paragraph14
abbrev admitted (reform known vouched : Bool) := !reform || known || vouched

theorem textualCase (k v : Bool) :
    ((words.drop 9).take 7 = ["בראשונה", "היו", "מקבלין", "עדות", "החדש", "מכל", "אדם"] ∧
     (words.drop 18).take 7 = ["התקינו", "שלא", "יהו", "מקבלין", "אלא", "מן", "המכירין:"]) ∧
    (admitted false k v ≠ admitted true k v ↔ k = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases v <;> decide

theorem consequence (k : Bool) :
    ((words.drop 1).take 8 = ["אם", "אינן", "מכירין", "אותו", "משלחין", "עמו", "אחר", "להעידו"] ∧
     (words.drop 26).take 3 = ["מאי", "אחר", "חד"]) ∧
    (admitted true k true ≠ admitted true k false ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RecognitionOfTheMoonWitness
