import VerifiedTalmud.Catalog
/-! 4b:8–9. Source asked. Liable outside. -/
namespace Talmud.CollectionFromSlaughter
open Catalog

def paragraph8 : List String := ["אשכחן", "זביחה", "וזריקה", "קבלה", "מנלן"]
def paragraph9 : List String := ["וכי", "תימא", "לילף", "מזביחה", "וזריקה", "מה", "לזביחה", "וזריקה", "שכן", "עבודה", "שחייבין", "עליה", "בחוץ"]

def words : List String := paragraph8 ++ paragraph9
abbrev derive4770 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["אשכחן", "זביחה", "וזריקה", "קבלה", "מנלן"]) ∧
    (derive4770 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["שכן", "עבודה", "שחייבין", "עליה", "בחוץ"]) ∧
    (derive4770 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollectionFromSlaughter
