import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 61a:4. The baraita of Rabbi Yehuda used against the proposed attribution in 61a:2.
MODEL: In the two respects compared, both offerings are eligible themselves but only the peace offering transmits eligibility to a substitute.
-/
namespace Talmud.EleventhDistinction
open Catalog

def admissible (v : Person) (eleventh derivative : Prop) :=
  v = «rabbi-yehudah-b-ilai» ∧ ¬ (eleventh ∧ derivative)

def attribution4 : List String := ["וכי", "תימא", "ר\"מ", "למאי", "דסבירא", "ליה", "קאמר", "והתניא", "אין", "בין", "אחד", "עשר", "לשלמים", "אלא", "שזה", "עושה", "קדושה", "ליקרב", "וזה", "אין", "עושה", "קדושה", "ליקרב", "דברי", "ר'", "יהודה", "קדוש", "ליקרב", "הוא", "דלא", "הוא", "עביד", "הא", "איהו", "גופיה", "קריב"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution4.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem distinction (d : Prop) :
    (participant «rabbi-meir» = true) ∧
    ((admissible «rabbi-yehudah-b-ilai» False d ↔ admissible «rabbi-yehudah-b-ilai» True d)
      ↔ ¬ d) := by
  refine ⟨by decide, ?_⟩
  simp [admissible]

theorem noTransmission :
    (participant «rabbi-meir» = true) ∧
    (¬ (∀ e, admissible «rabbi-yehudah-b-ilai» e False →
      admissible «rabbi-yehudah-b-ilai» e True)) := by
  refine ⟨by decide, ?_⟩
  intro h
  simpa [admissible] using h True (by simp [admissible])

end Talmud.EleventhDistinction
