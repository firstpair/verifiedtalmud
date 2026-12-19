import VerifiedTalmud.Catalog
/-! 25a:1–2. Pressing season. No. -/
namespace Talmud.JudeaNotGalilee
open Catalog

def paragraph1 : List String := ["המדומעות", "נאמנין", "עליהם", "בשעת", "הגיתות", "והבדים", "וקודם", "לגיתות", "שבעים", "יום:"]
def paragraph2 : List String := ["גמ׳", "ביהודה", "אין", "ובגליל", "לא", "מ\"ט"]

def words : List String := paragraph1 ++ paragraph2
abbrev trusted4847 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["נאמנין", "עליהם", "בשעת", "הגיתות", "והבדים"]) ∧
    (trusted4847 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["ביהודה", "אין", "ובגליל", "לא"]) ∧
    (trusted4847 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudeaNotGalilee
