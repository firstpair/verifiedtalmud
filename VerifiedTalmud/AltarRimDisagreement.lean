import VerifiedTalmud.Catalog
/-! 62a:9. Compare Rabbi and Rabbi Yose ben Yehuda on the referent of the term alone. The objection asks separately whether its absence invalidates the altar. Compare two hypothetical descriptions. Determine when Rabbi’s feature changes while Rabbi Yose’s stays fixed. -/
namespace Talmud.AltarRimDisagreement
open Catalog

def words : List String := ["אלא", "מעתה", "כיור", "לרבי", "וסובב", "לרבי", "יוסי", "ברבי", "יהודה", "הכי", "נמי", "דמעכב", "דכתי'", "(שמות", "כז,", "ה)", "ונתתה", "אותה", "תחת", "כרכוב", "המזבח", "מלמטה", "ותניא", "איזהו", "כרכוב", "רבי", "אומר", "זה", "כיור", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "זה", "הסובב"]

abbrev feature (p : Person) (carving ledge : Bool) := if p = «rabi» then carving else ledge

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 25).take 1 = ["רבי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 6).take 1 = ["יוסי"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 25).take 4 = ["רבי", "אומר", "זה", "כיור"] ∧
     (words.drop 29).take 7 = ["רבי", "יוסי", "ברבי", "יהודה", "אומר", "זה", "הסובב"]) ∧
    (feature «rabi» c l ≠ feature «rabbi-yose-b-yehudah» c l ↔ c ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence (a b c d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 2).take 7 = ["כיור", "לרבי", "וסובב", "לרבי", "יוסי", "ברבי", "יהודה"]) ∧
    ((feature «rabi» a b ≠ feature «rabi» c d ∧ feature «rabbi-yose-b-yehudah» a b = feature «rabbi-yose-b-yehudah» c d) ↔ a ≠ c ∧ b = d) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.AltarRimDisagreement
