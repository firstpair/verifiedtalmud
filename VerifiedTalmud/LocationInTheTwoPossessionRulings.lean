import VerifiedTalmud.Catalog
/-! 12a:14–16. Formalize the historical acquisition rule as presented in this stage of the debate. Limit the inference to the suggested location distinction between the two baraitot. -/
namespace Talmud.LocationInTheTwoPossessionRulings
open Catalog

def paragraph14 : List String := ["והתניא", "החזיק", "בקרקע", "קנה", "עבדים"]
def paragraph15 : List String := ["התם", "בעומדין", "בתוכה"]
def paragraph16 : List String := ["מכלל", "דהאי", "לא", "קנה", "כשאין", "עומדין", "בתוכה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev acquisition (possession withinBounds : Bool) := possession && withinBounds

theorem textualCase (w : Bool) :
    ((words.drop 1).take 4 = ["החזיק", "בקרקע", "קנה", "עבדים"] ∧
     (words.drop 5).take 3 = ["התם", "בעומדין", "בתוכה"]) ∧
    (acquisition true w ≠ acquisition false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 8).take 7 = ["מכלל", "דהאי", "לא", "קנה", "כשאין", "עומדין", "בתוכה"]) ∧
    (acquisition true w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LocationInTheTwoPossessionRulings
