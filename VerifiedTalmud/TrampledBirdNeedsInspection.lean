import VerifiedTalmud.Catalog
/-! 56b:8. The flags mark that the bird survived twenty-four hours, that it was inspected after slaughter, and the view requiring inspection. On the mishna’s view survival alone suffices. On his view every case listed requires inspection after slaughter, so survival without inspection is not enough. -/
namespace Talmud.TrampledBirdNeedsInspection
open Catalog

def words : List String := ["דרסה", "וטרפה", "בכותל:", "א\"ר", "אלעזר", "בן", "אנטיגנוס", "משום", "רבי", "אלעזר", "בר'", "ינאי", "אחת", "זו", "ואחת", "זו", "צריכה", "בדיקה:"]

abbrev kosherBird (survivedDay inspected inspectionView : Bool) : Bool := survivedDay && (!inspectionView || inspected)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-antigonos» then decide ((words.drop 4).take 4 = ["אלעזר", "בן", "אנטיגנוס", "משום"]) else
  if p = «rebbi-eleazar-b-rebbi-yannai» then decide ((words.drop 8).take 4 = ["רבי", "אלעזר", "בר'", "ינאי"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rebbi-eleazar-b-antigonos» = true ∧
     inPassage «rebbi-eleazar-b-rebbi-yannai» = true ∧
     (words.drop 0).take 2 = ["דרסה", "וטרפה"]) ∧
    (kosherBird true i false = true ∧ (kosherBird s i false = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rebbi-eleazar-b-antigonos» = true ∧
     inPassage «rebbi-eleazar-b-rebbi-yannai» = true ∧
     (words.drop 12).take 5 = ["אחת", "זו", "ואחת", "זו", "צריכה"]) ∧
    (kosherBird s i true = true ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.TrampledBirdNeedsInspection
