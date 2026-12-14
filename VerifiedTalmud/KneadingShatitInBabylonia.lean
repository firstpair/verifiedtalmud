import VerifiedTalmud.Catalog
/-! 156a:6. The first flag marks that people heeded him, the second that no tanna permits the practice. Levi notes that no one heeded him. He had no power to forbid it because Rabbi Yosei son of Rabbi Yehuda permits kneading shatit on Shabbat, so both conditions fail. -/
namespace Talmud.KneadingShatitInBabylonia
open Catalog

def words : List String := ["כתיב", "אפינקסיה", "דלוי", "אמרית", "קדם", "רבי", "ומנו", "רבינו", "הקדוש", "על", "דהוו", "גבלין", "שתיתא", "בבבל", "והוה", "צוח", "רבי", "ומנו", "רבינו", "הקדוש", "על", "דהוו", "גבלין", "שתיתא", "ולית", "דשמיע", "ליה", "ולית", "חילא", "בידיה", "למיסר", "מדרבי", "יוסי", "בר'", "יהודה"]

abbrev mayProhibit (heeded noPermittingAuthority : Bool) : Bool := heeded && noPermittingAuthority

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 1).take 2 = ["אפינקסיה", "דלוי"]) else
  if p = «rabi» then decide ((words.drop 3).take 3 = ["אמרית", "קדם", "רבי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 31).take 4 = ["מדרבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (h n : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 9).take 5 = ["על", "דהוו", "גבלין", "שתיתא", "בבבל"]) ∧
    (mayProhibit false n = false ∧ (mayProhibit h n = true → h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> decide

theorem consequence (h n : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 27).take 4 = ["ולית", "חילא", "בידיה", "למיסר"]) ∧
    (mayProhibit h false = false ∧ (mayProhibit h n = true ↔ h = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> decide

end Talmud.KneadingShatitInBabylonia
