import VerifiedTalmud.Catalog
/-! 7b:4. A true flag marks those already born. The reply turns on the choice of the word for source instead of the word for womb. -/
namespace Talmud.SongFromTheWomb
open Catalog

def words : List String := ["ורב", "נחמן", "בהאי", "קרא", "דרבי", "אבהו", "מאי", "דריש", "ביה", "מיבעי", "ליה", "לכדתניא", "היה", "ר\"מ", "אומר", "מנין", "שאפילו", "עוברים", "שבמעי", "אמן", "אמרו", "שירה", "על", "הים", "שנאמר", "במקהלות", "ברכו", "אלהים", "ה'", "ממקור", "ישראל", "ואידך", "אם", "כן", "לימא", "קרא", "מבטן", "מאי", "ממקור", "על", "עסקי", "מקור"]

abbrev sang (_born : Bool) := true
abbrev teaches (wordIsSource : Bool) := wordIsSource

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["נחמן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 5).take 1 = ["אבהו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 17).take 7 = ["עוברים", "שבמעי", "אמן", "אמרו", "שירה", "על", "הים"]) ∧
    (sang b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 32).take 10 = ["אם", "כן", "לימא", "קרא", "מבטן", "מאי", "ממקור", "על", "עסקי", "מקור"]) ∧
    (teaches w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SongFromTheWomb
