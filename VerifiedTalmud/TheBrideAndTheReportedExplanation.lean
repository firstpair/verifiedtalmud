import VerifiedTalmud.Catalog
/-! 86b:6. The first reporting formula identifies Rabbi Ḥiyya bar Abba as transmitter and the second identifies Rabbi Yoḥanan as the cited speaker. The report gives the bride’s embarrassment as the explanation. Track the originating speaker separately from the transmitter. -/
namespace Talmud.TheBrideAndTheReportedExplanation
open Catalog

def words : List String := ["הכלה", "הופכת", "את", "פניה", "וכו':", "מ\"ט", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מפני", "שהיא", "בושה"]

abbrev report := («rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»)
abbrev explains (speaker : Person) (embarrassed : Bool) := speaker = report.2 ∧ embarrassed = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 6).take 4 = ["א\"ר", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["הכלה", "הופכת", "את", "פניה"] ∧
     (words.drop 6).take 6 = ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן"]) ∧
    (report.1 = «rabbi-chiyya-b-abba» ∧ report.2 = «rabbi-yochanan-b-napacha» ∧ report.1 ≠ report.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["מפני", "שהיא", "בושה"]) ∧
    ((explains «rabbi-yochanan-b-napacha» b ↔ b = true) ∧ ¬ explains «rabbi-chiyya-b-abba» b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheBrideAndTheReportedExplanation
