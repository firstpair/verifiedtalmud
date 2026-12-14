import VerifiedTalmud.Catalog
/-! 48b:8. The flags record that the slave is kept for a time and that he refused circumcision outright. The Sages took every case as a refusal. The same flags. Where he has settled it, it is settled and he may not be kept. -/
namespace Talmud.SlaveWhoRefusedOutright
open Catalog

def words : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "פפא", "כמאן", "דלא", "כר'", "עקיבא", "דאי", "ר\"ע", "האמר", "אין", "מקיימין", "אמר", "להו", "רב", "פפא", "אפילו", "תימא", "ר'", "עקיבא", "הני", "מילי", "היכא", "דלא", "פסקא", "למילתיה", "אבל", "היכא", "דפסקא", "למילתיה", "פסקא"]

abbrev clashesWithAkiva (keptForATime refusedOutright : Bool) := keptForATime && refusedOutright

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 16).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 21).take 3 = ["עקיבא", "הני", "מילי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 3 = ["האמר", "אין", "מקיימין"]) ∧
    (clashesWithAkiva k true = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 4 = ["היכא", "דלא", "פסקא", "למילתיה"]) ∧
    (clashesWithAkiva k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SlaveWhoRefusedOutright
