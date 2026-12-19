import VerifiedTalmud.Catalog
/-! 21a:1–2. Creeping creatures. And for animals. -/
namespace Talmud.BirdAndAnimalBlood
open Catalog

def paragraph1 : List String := ["אוציא", "דם", "שרצים", "שאין", "בהם", "טומאה", "חמורה", "אוציא", "דם", "ביצים", "שאין", "מין", "בשר", "דם", "דגים", "דם", "חגבים", "שכולו", "היתר"]
def paragraph2 : List String := ["(ויקרא", "ז,", "כו)", "לעוף", "ולבהמה", "אי", "מה", "עוף", "שאין", "בה", "כלאים", "אף", "בהמה", "שאין", "בה", "כלאים", "ת\"ל", "ולבהמה"]

def words : List String := paragraph1 ++ paragraph2
abbrev included4268 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["אוציא", "דם", "שרצים", "שאין", "בהם", "טומאה", "חמורה"]) ∧
    (included4268 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 2 = ["ת\"ל", "ולבהמה"]) ∧
    (included4268 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdAndAnimalBlood
