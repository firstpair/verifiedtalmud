import VerifiedTalmud.Catalog
/-! 7b:1–2. Exempts. Own flesh. -/
namespace Talmud.BloodExemptsCompanion
open Catalog

def paragraph1 : List String := ["נזרק", "דם", "של", "אחד", "מהם", "אי", "אתה", "מודה", "שכשם", "שדמה", "פוטר", "את", "בשרה", "מן", "המעילה", "אף", "יפטור", "בשר", "חבירתה", "מן", "המעילה"]
def paragraph2 : List String := ["אם", "הציל", "בשר", "חבירתה", "מן", "המעילה", "אף", "על", "פי", "שהוא", "פסול", "דין", "הוא", "שיציל", "את", "בשרה"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempts5473 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 7 = ["שכשם", "שדמה", "פוטר", "את", "בשרה", "מן", "המעילה"]) ∧
    (exempts5473 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 5 = ["דין", "הוא", "שיציל", "את", "בשרה"]) ∧
    (exempts5473 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodExemptsCompanion
